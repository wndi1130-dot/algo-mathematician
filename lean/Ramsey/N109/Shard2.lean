import Ramsey.N109.Data

namespace Ramsey.N109

def seg2 : List Nat := [43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64]

theorem shard2 : seg2.all cert.chk = true := by decide +kernel

end Ramsey.N109
