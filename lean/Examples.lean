import FastExact

/- These evaluations are regression tests. No proof uses machine evaluation. -/
namespace Rectangles.Fast

#eval (List.range 8).map (fun i => count (i+1))
#eval (List.range 16).map (fun i => calculate (i+1) 3)
#eval (List.range 16).map (fun i => read 0 (i+1) (sieve 0 16))
#eval count 1024
#eval calculate 1024 7
#eval count 10000

end Rectangles.Fast
