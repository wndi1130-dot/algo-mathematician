import Ramsey.N109.Data

namespace Ramsey.N109

def seg4 : List Nat := [102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113]

theorem shard4 : seg4.all cert.chk = true := by decide +kernel

end Ramsey.N109
