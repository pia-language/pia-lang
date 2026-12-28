// The same server on Go's goroutines and net package, with no HTTP library
// (../README.md): gonet <workers> <port> <connections>.
package main

import (
	"net"
	"os"
	"runtime"
	"strconv"
	"sync"
)

var answer = []byte("HTTP/1.1 200 OK\r\nContent-Type: text/plain\r\nContent-Length: 4\r\n\r\npong")

// How much of the empty line that ends a request was seen, after byte c.
func next(seen int, c byte) int {
	switch {
	case c == '\r' && seen == 2:
		return 3
	case c == '\r':
		return 1
	case c == '\n' && (seen == 1 || seen == 3):
		return seen + 1
	}
	return 0
}

func talk(s net.Conn) {
	defer s.Close()
	var buf [1024]byte
	seen := 0
	for {
		n, err := s.Read(buf[:])
		if err != nil {
			return
		}
		for _, c := range buf[:n] {
			if seen = next(seen, c); seen == 4 {
				seen = 0
				if _, err := s.Write(answer); err != nil {
					return
				}
			}
		}
	}
}

func main() {
	workers, _ := strconv.Atoi(os.Args[1])
	many, _ := strconv.Atoi(os.Args[3])
	runtime.GOMAXPROCS(workers)
	l, err := net.Listen("tcp4", "127.0.0.1:"+os.Args[2])
	if err != nil {
		os.Exit(1)
	}
	var tasks sync.WaitGroup
	for i := 0; i < many; i++ {
		s, err := l.Accept()
		if err != nil {
			os.Exit(3)
		}
		tasks.Add(1)
		go func() {
			defer tasks.Done()
			talk(s)
		}()
	}
	tasks.Wait()
	l.Close()
}
