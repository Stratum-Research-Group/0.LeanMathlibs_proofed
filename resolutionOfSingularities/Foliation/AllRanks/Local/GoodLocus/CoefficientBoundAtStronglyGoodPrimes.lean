import Foliation.AllRanks.Local.GoodLocus.CoefficientsInDerivationBasis
import Foliation.AllRanks.Local.GoodLocus.CentredMonomialValuation

universe u

namespace Foliation.AllRanks.Local.GoodLocus

open GoodLocus Statement.RationalCharts Statement.CompleteModels Foliation.Statement

theorem nsmul_coe_withTop_int (n : ℕ) (z : ℤ) : n • ((z : ℤ) : WithTop ℤ) = ((n * z : ℤ) : WithTop ℤ) := by
  rw [← WithTop.coe_nsmul, nsmul_eq_mul]

theorem preservingDerivationsInValuationSpan_of_isStronglyGood_of_closedPoint_isOpen_centredMonomialValuationExists (h3 : StronglyGoodImpliesValuationSpan.{u}) (h8a : StronglyGoodLocusOpen.{u}) (hmono : CentredMonomialValuationExists.{u}) : ValuationSpanOnStronglyGoodLocus.{u} := by
  intro k _ _ _ B _ _ _ _ L _ _ _ _ _ hreg TT hfree hfin hinv Q hQ hSG μ hdiv hcen θ hθspan hθΛ
  by_cases hQmax : Q.IsMaximal
  · exact h3 k B L Q (hreg Q) TT hfree hfin hinv hSG μ hdiv hcen θ hθspan hθΛ
  classical
  let bs := Module.Free.chooseBasis B TT
  have : Finite (Module.Free.ChooseBasisIndex B TT) := Module.Finite.finite_basis bs
  have : Fintype (Module.Free.ChooseBasisIndex B TT) := Fintype.ofFinite _
  obtain ⟨c, hc⟩ := exists_coords_extendedBasisDerivation (L := L) TT bs hθspan
  rw [hc]
  refine inValuationRingSpan_of_coords_nonneg TT bs μ c ?_
  by_contra hneg
  push Not at hneg
  obtain ⟨j1, hj1⟩ := hneg
  obtain ⟨j0, -, hj0⟩ := Finset.exists_min_image Finset.univ (fun j => μ (c j)) ⟨j1, Finset.mem_univ _⟩
  have hlt : μ (c j0) < 0 := lt_of_le_of_lt (hj0 j1 (Finset.mem_univ _)) hj1
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hlt)
  rw [← hm] at hlt
  have hm0 : m < 0 := by exact_mod_cast hlt
  set b : ℕ := (-m).toNat with hbdef
  have hbm : (b : ℤ) = -m := Int.toNat_of_nonneg (by omega)
  obtain ⟨s, hs⟩ := hdiv.2.1 1
  have hs0 : s ≠ 0 := by
    intro h0; rw [h0, AddValuation.map_zero] at hs; exact WithTop.top_ne_coe hs
  set u : L := c j0 * s ^ b with hudef
  have hu : μ u = 0 := by
    rw [hudef, AddValuation.map_mul, AddValuation.map_pow, hs, nsmul_coe_withTop_int, ← hm, ← WithTop.coe_add]
    rw [← WithTop.coe_zero]; congr 1; rw [hbm]; ring

  obtain ⟨g, hgQ, hg⟩ := h8a k B hreg TT hfree hfin hinv Q hSG
  obtain ⟨p, hp, hQp, hgp, μ', hdiv', hcen', hμs, hμu, hθ'⟩ :=
    hmono k B L Q hQmax μ hdiv hcen θ hθΛ s hs 1 (fun _ => u) (fun _ => hu) g hgQ 2 (by norm_num)
  have hSGp : IsStronglyGood (localizeDerivationModule TT p) := hg p hgp
  obtain ⟨v, hv⟩ := hdiv'.2.1 1
  have hspan' : v • θ ∈ Submodule.span L (fractionFieldExtensions (L := L) TT) := Submodule.smul_mem _ v hθspan
  have hΛ' : PreservesValuation μ' (v • θ) := by
    intro f
    rw [Derivation.smul_apply, smul_eq_mul, AddValuation.map_mul, hv, add_comm]
    exact hθ' f
  have hL3 := h3 k B L p (hreg p) TT hfree hfin hinv hSGp μ' hdiv' hcen' (v • θ) hspan' hΛ'
  rw [hc, Finset.smul_sum] at hL3
  simp_rw [smul_smul] at hL3
  have hnn := coords_nonneg_of_inValuationRingSpan TT bs μ' (fun b => (hcen' b).1) (fun j => v * c j) hL3 j0

  have hcj0 : c j0 = u * (s ^ b)⁻¹ := by
    rw [hudef, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hs0), mul_one]
  have hval : μ' (v * c j0) = (((1 - 2 * b : ℤ)) : WithTop ℤ) := by
    rw [hcj0, AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_inv, AddValuation.map_pow, hv,
      hμu 0, hμs, nsmul_coe_withTop_int, ← WithTop.LinearOrderedAddCommGroup.coe_neg, zero_add, ← WithTop.coe_add]
    congr 1; push_cast; ring
  rw [hval] at hnn
  have : (0 : ℤ) ≤ 1 - 2 * b := by exact_mod_cast hnn
  have hb1 : 1 ≤ b := by omega
  omega

end Foliation.AllRanks.Local.GoodLocus
