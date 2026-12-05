import LeanVerify.Transitions
namespace LeanVerify
def deviceslash_gateSupplySafe (st : ContractState) : Prop :=
  st.totalSupply <= deviceslash_gateMaxCap ∧ st.senderBalance <= st.totalSupply
end LeanVerify
