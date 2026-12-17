import Foliation.Curves.GlobalStep.VeryGoodAtOneMaximalIdealStatement
import Foliation.Curves.GlobalStep.TransportAlongAutomorphism
import Foliation.Curves.GlobalStep.UnitMulDerivationGood
import Foliation.Curves.GlobalStep.RootExtensionIntegralClosure

namespace Foliation.Curves.LocalToGlobal
open Desingularization.LogRegularModels Compat.Torification Statement.CompleteModels

universe u

theorem zpow_mem_of_mem_of_inv_mem {k L : Type u} [Field k] [Field L] [Algebra k L] {S : Subalgebra k L} {x : L} (h : x ∈ S)
    (h' : x⁻¹ ∈ S) : ∀ z : ℤ, x ^ z ∈ S
  | (z : ℕ) => by rw [zpow_natCast]; exact pow_mem h z
  | Int.negSucc z => by rw [zpow_negSucc, ← inv_pow]; exact pow_mem h' _

set_option maxHeartbeats 800000 in
theorem vgDataAt_mul_units {k K L : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] [Field L] [Algebra K L]
    [Algebra k L] [IsScalarTower k K L] (D : Derivation k K K) (l fπ : K) {r : ℕ} (n : Fin r → L) (a : Fin r → ℕ)
    (c0 : Fin r → ℤ) (Ot : Subalgebra k L) (M : Ideal Ot) {m : ℕ} (hm : 0 < m) (w : Fin r → L) (υ : Fin r → K)
    (hw : ∀ i, w i ^ m = algebraMap K L (υ i))
    (hwS : ∀ i, w i ≠ 0 ∧ w i ∈ Desingularization.LogRegularModels.localizationAt Ot M ∧ (w i)⁻¹ ∈ Desingularization.LogRegularModels.localizationAt Ot M)
    (hυS : ∀ i, algebraMap K L (υ i) ∈ Desingularization.LogRegularModels.localizationAt Ot M ∧ (algebraMap K L (υ i))⁻¹ ∈ Desingularization.LogRegularModels.localizationAt Ot M)
    (h : GlobalStep.KummerVeryGoodDataAt D l fπ n a c0 Ot M) : GlobalStep.KummerVeryGoodDataAt D l fπ (fun i => w i * n i) a c0 Ot M := by
  obtain ⟨hM, ⟨u, hu0, hu, hui, hfu⟩, hreg, hv2a, hv2b, hv4⟩ := h
  set S := Desingularization.LogRegularModels.localizationAt Ot M with hSdef
  have hw0 : ∀ i, w i ≠ 0 := fun i => (hwS i).1
  refine ⟨hM, ⟨u * ∏ i, (w i)⁻¹ ^ a i, ?_, ?_, ?_, ?_⟩, hreg, fun i => ?_, fun c hc hsum i => ?_, ?_⟩
  · exact mul_ne_zero hu0 (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (inv_ne_zero (hw0 i)))
  · exact S.mul_mem hu (Subalgebra.prod_mem _ fun i _ => pow_mem (hwS i).2.2 _)
  · rw [mul_inv, ← Finset.prod_inv_distrib]
    refine S.mul_mem hui (Subalgebra.prod_mem _ fun i _ => ?_)
    rw [← inv_pow, inv_inv]; exact pow_mem (hwS i).2.1 _
  · rw [hfu, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← mul_pow, ← mul_assoc, inv_mul_cancel₀ (hw0 i), one_mul]
  · refine ⟨S.mul_mem (hwS i).2.1 (hv2a i).1, ?_⟩
    rw [GlobalStep.isNonunitIn_unit_mul_iff (hw0 i) (hwS i).2.1 (hwS i).2.2]
    exact (hv2a i).2
  · have hc' : ∀ j, c j * w j ∈ S := fun j => S.mul_mem (hc j) (hwS j).2.1
    have hsum' : (∑ j, (c j * w j) * n j) ∈ GlobalStep.maximalIdealSqSet S := by
      have e : (∑ j, (c j * w j) * n j) = ∑ j, c j * (w j * n j) :=
        Finset.sum_congr rfl fun j _ => by ring
      rw [e]; exact hsum
    have h1 := hv2b _ hc' hsum' i
    rw [mul_comm, GlobalStep.isNonunitIn_unit_mul_iff (hw0 i) (hwS i).2.1 (hwS i).2.2] at h1
    exact h1
  · intro δ hδ θ'
    obtain ⟨h1, h2, h3⟩ := hv4 δ hδ
    set g : L := ∏ i, n i ^ c0 i with hg
    set v : L := (∏ i, w i ^ c0 i)⁻¹ with hv
    have hW0 : (∏ i, w i ^ c0 i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hw0 i)
    have hv0 : v ≠ 0 := inv_ne_zero hW0
    have hvS : v ∈ S := by
      rw [hv, ← Finset.prod_inv_distrib]
      exact Subalgebra.prod_mem _ fun i _ => by
        rw [← zpow_neg]; exact zpow_mem_of_mem_of_inv_mem (hwS i).2.1 (hwS i).2.2 _
    have hviS : v⁻¹ ∈ S := by
      rw [hv, inv_inv]
      exact Subalgebra.prod_mem _ fun i _ => zpow_mem_of_mem_of_inv_mem (hwS i).2.1 (hwS i).2.2 _
    let θd : Derivation k L L := g⁻¹ • δ
    have hθd : ∀ x, θd x = g⁻¹ * δ x := fun x => rfl
    have hθ' : ∀ x, θ' x = v * θd x := by
      intro x
      show (∏ i, (w i * n i) ^ c0 i)⁻¹ * δ x = v * (g⁻¹ * δ x)
      rw [hv, hg, ← mul_assoc, ← mul_inv, ← Finset.prod_mul_distrib]
      congr 2
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [mul_zpow]
    have h1' : ∀ s ∈ S, θd s ∈ S := h1

    have hθw : ∀ i, ∃ ρ ∈ S, θd (w i) = w i * ρ := by
      intro i
      refine ⟨θd (w i ^ m) * (w i ^ m)⁻¹ * algebraMap k L ((m : k)⁻¹), ?_, ?_⟩
      · refine S.mul_mem (S.mul_mem (h1' _ ?_) ?_) (S.algebraMap_mem _)
        · rw [hw i]; exact (hυS i).1
        · rw [hw i]; exact (hυS i).2
      · rw [GlobalStep.derivation_apply_eq_of_pow_charZero θd m hm (w i)]; ring
    refine ⟨fun s hs => ?_, fun i => ?_, ?_⟩
    · rw [hθ']; exact S.mul_mem hvS (h1' s hs)
    · obtain ⟨c, hc, hcn⟩ := h2 i
      have hcn' : θd (n i) = n i * c := hcn
      obtain ⟨ρ, hρ, hρe⟩ := hθw i
      refine ⟨v * (c + ρ), S.mul_mem hvS (S.add_mem hc hρ), ?_⟩
      rw [hθ', Derivation.leibniz, smul_eq_mul, smul_eq_mul, hcn', hρe]; ring
    · have hloc : IsLocalRing S := hreg.toIsLocalRing
      have hU := GlobalStep.unitMulDerivationLogCanonicalIff k L S hloc θd h1' v hv0 hvS hviS
      have e : θ' = fun z => v * θd z := funext hθ'
      rw [e]; exact hU.2 h3

end Foliation.Curves.LocalToGlobal
