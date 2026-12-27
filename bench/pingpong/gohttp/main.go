// The same answer from Go's net/http, which reads each request in full
// (../README.md): gohttp <workers> <port> <connections>.
package main

import (
	"io"
	"net"
	"net/http"
	"os"
	"runtime"
	"strconv"
	"sync"
)

func main() {
	workers, _ := strconv.Atoi(os.Args[1])
	many, _ := strconv.Atoi(os.Args[3])
	runtime.GOMAXPROCS(workers)
	l, err := net.Listen("tcp4", "127.0.0.1:"+os.Args[2])
	if err != nil {
		os.Exit(1)
	}
	var open sync.WaitGroup
	open.Add(many)
	server := http.Server{
		Handler: http.HandlerFunc(func(w http.ResponseWriter, _ *http.Request) {
			h := w.Header()
			h["Content-Type"] = []string{"text/plain"}
			h["Date"] = nil
			io.WriteString(w, "pong")
		}),
		ConnState: func(_ net.Conn, s http.ConnState) {
			if s == http.StateClosed {
				open.Done()
			}
		},
	}
	go server.Serve(l)
	open.Wait()
	server.Close()
}
