import Ramsey.N109.Data

namespace Ramsey.N109

def seg1 : List Nat := [23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42]

theorem shard1 : seg1.all cert.chk = true := by decide +kernel

end Ramsey.N109
