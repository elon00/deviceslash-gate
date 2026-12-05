import LeanVerify.Invariants
namespace LeanVerify
theorem deviceslash_gate_reentrancy_blocked (st : ContractState) (amt val : Nat)
    (hLock : st.locked != 1) : deviceslash_gateMint st amt val = none := by
  simp [deviceslash_gateMint, hLock]

theorem deviceslash_gate_underpaid_rejected (st : ContractState) (amt val : Nat)
    (hUnder : val < amt * deviceslash_gateUnitCostWei) : deviceslash_gateMint st amt val = none := by
  unfold deviceslash_gateMint
  simp [Nat.not_le_of_lt hUnder]

theorem deviceslash_gate_zero_owner_rejected (st : ContractState) :
    deviceslash_gateAcceptOwner st 0 = none := by
  simp [deviceslash_gateAcceptOwner]
end LeanVerify
