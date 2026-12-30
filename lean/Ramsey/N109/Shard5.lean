import Ramsey.N109.Data

namespace Ramsey.N109

def seg5 : List Nat := [114, 115, 116, 117, 118, 119, 120, 121, 122]

theorem shard5 : seg5.all cert.chk = true := by decide +kernel

end Ramsey.N109
