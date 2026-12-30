import Ramsey.N109.Data

namespace Ramsey.N109

def seg0 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]

theorem shard0 : seg0.all cert.chk = true := by decide +kernel

end Ramsey.N109
