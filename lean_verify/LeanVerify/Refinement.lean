import LeanVerify.Correctness
namespace LeanVerify
def deviceslash_gateInit : ContractState :=
  { owner := 1, pendingOwner := 2, locked := 1, totalSupply := 0, senderBalance := 0 }
example : (deviceslash_gateMint deviceslash_gateInit 2 (2 * deviceslash_gateUnitCostWei)).isSome = true := by decide
example : deviceslash_gateMint { deviceslash_gateInit with locked := 2 } 1 deviceslash_gateUnitCostWei = none := by decide
example : deviceslash_gateAcceptOwner deviceslash_gateInit 0 = none := by decide
end LeanVerify
