import Foliation.AllRanks.Local.TerminalCase.ListWithLowerBoundForConstant
import Foliation.AllRanks.Local.RuleLists.ListLeadingCoefficient

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open Curves.LocalToGlobal StrictHenselianSetting Curves.Local.Derivations GradedData RuleLists Polynomial

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {S : StrictHenselianSetting k Ω E}

theorem ev_eq_zero_of_mem_centrePrime (hS : S.IsStandardRings) (a : S.affineRing) (ha : a ∈ S.centrePrime) : S.residueEval (a : E) = 0 := by
  have hO : (a : E) ∈ S.localRing := A_le_O_of_isStandardRings hS a.2
  rw [hS.residueEval_eq_residueMap _ hO]
  refine (hS.residueMap_eq_zero_iff _ hO).mpr ?_
  by_cases h0 : (a : E) = 0
  · exact Or.inl h0
  · right
    intro hinv
    have h : (a : E)⁻¹ ∈ (S.localRing : Set E) := hinv
    rw [hS.localRing_eq] at h
    obtain ⟨u, v, hv, he⟩ := h
    have hv0 : (v : E) ≠ 0 := coe_ne_zero_of_not_mem_centrePrime hS v hv
    have hva : v = u * a := by
      apply Subtype.ext
      rw [eq_div_iff hv0] at he
      rw [MulMemClass.coe_mul, ← he, mul_comm, ← mul_assoc, mul_inv_cancel₀ h0, one_mul]
    exact hv (hva ▸ S.centrePrime.mul_mem_left u ha)

theorem memRingOutsidePrime_of_ev_ne_zero (hS : S.IsStandardRings) {s : E} (hs : s ∈ S.affineRing) (h0 : S.residueEval s ≠ 0) : MemRingOutsidePrime S s :=
  ⟨⟨s, hs⟩, rfl, fun h => h0 (ev_eq_zero_of_mem_centrePrime hS ⟨s, hs⟩ h)⟩

theorem exists_memRingOutsidePrime_mul_param_isIntegral (hS : S.IsStandardRings) (i : Fin S.dim) : ∃ s : E, MemRingOutsidePrime S s ∧ IsIntegral S.affineRing (s * S.regularParams i) := by
  obtain ⟨s, hs, h0, hi⟩ := exists_mul_n_isIntegral hS i
  exact ⟨s, memRingOutsidePrime_of_ev_ne_zero hS hs h0, hi⟩

theorem exists_cofactors (hS : S.IsStandardRings) (a : S.affineRing) (ha : a ∈ S.centrePrime) :
    ∃ c : Fin S.dim → E, (∀ i, c i ∈ S.kummerNormalization) ∧ (a : E) = ∑ i, S.regularParams i * c i := by
  classical
  obtain ⟨hreg, hspan, -⟩ := hS.kummerNormalization_regular
  have hO : (a : E) ∈ S.kummerNormalization := O_le_Osharp_of_isStandardRings hS (A_le_O_of_isStandardRings hS a.2)
  let x : S.kummerNormalization := ⟨a, hO⟩
  have hx : x ∈ IsLocalRing.maximalIdeal S.kummerNormalization := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    rintro ⟨u, hu⟩
    have h1 : (x : E) * (((u⁻¹ : S.kummerNormalizationˣ) : S.kummerNormalization) : E) = 1 := by
      rw [← hu]; exact congrArg Subtype.val u.mul_inv
    have h2 := congrArg S.residueEval h1
    rw [hS.residueEval_mul _ (hS.kummerNormalization_le hO) _ (hS.kummerNormalization_le ((u⁻¹ : S.kummerNormalizationˣ) : S.kummerNormalization).2), ev_one_of_isStandardRings hS] at h2
    have h3 : S.residueEval (x : E) = 0 := ev_eq_zero_of_mem_centrePrime hS a ha
    rw [h3, zero_mul] at h2
    exact zero_ne_one h2
  rw [← hspan] at hx
  have hset : {b : S.kummerNormalization | ∃ i, (b : E) = S.regularParams i} = Set.range (fun i => (⟨S.regularParams i, hS.regularParams_mem i⟩ : S.kummerNormalization)) := by
    ext b
    simp only [Set.mem_setOf_eq, Set.mem_range]
    constructor
    · rintro ⟨i, hi⟩; exact ⟨i, Subtype.ext hi.symm⟩
    · rintro ⟨i, rfl⟩; exact ⟨i, rfl⟩
  rw [hset] at hx
  obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).mp hx
  refine ⟨fun i => (c i : E), fun i => (c i).2, ?_⟩
  have := congrArg Subtype.val hc
  simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul] at this
  rw [show (a : E) = (x : E) from rfl, ← this]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem exists_irreducible_factor_aeval_eq_zero {R A : Type*} [CommRing R] [IsDomain R] [WfDvdMonoid R[X]] [CommRing A] [IsDomain A]
    [Algebra R A] (x : A) (P : R[X]) (hP : P ≠ 0) (hx : aeval x P = 0) :
    ∃ Q : R[X], Irreducible Q ∧ aeval x Q = 0 := by
  have key : ∀ P : R[X], P ≠ 0 → aeval x P = 0 → ∃ Q : R[X], Irreducible Q ∧ aeval x Q = 0 := by
    intro P
    refine WfDvdMonoid.induction_on_irreducible P (fun h _ => absurd rfl h)
      (fun u hu _ hx => absurd hx (hu.map (aeval x)).ne_zero) ?_
    intro a i ha hi ih _ hx
    rw [_root_.map_mul] at hx
    rcases mul_eq_zero.mp hx with h | h
    · exact ⟨i, hi, h⟩
    · exact ih ha h
  exact key P hP hx

theorem lowerTowerGenerators_finite (S : StrictHenselianSetting k Ω E) (p : S.extendedTower.Index) : (lowerTowerGenerators S p).Finite := by
  unfold lowerTowerGenerators
  refine ((Set.finite_range _).union (Set.finite_range _)).union ((Set.finite_range S.extendedTower.elemAt).subset ?_)
  rintro v ⟨q, -, rfl⟩
  exact ⟨q, rfl⟩

open IntermediateField.algebraAdjoinAdjoin in

theorem exists_irreducible_over_lowerTowerGenerators (S : StrictHenselianSetting k Ω E) (p : S.extendedTower.Index) (a : Ω) (halg : IsAlgebraic (S.lowerTowerField p.1.val) a) :
    ∃ Q : Polynomial (Algebra.adjoin k (lowerTowerGenerators S p)), Irreducible Q ∧ Polynomial.aeval a Q = 0 := by
  classical
  have hfin := lowerTowerGenerators_finite S p
  have hfg : (Algebra.adjoin k (lowerTowerGenerators S p)).FG := ⟨hfin.toFinset, by rw [Set.Finite.coe_toFinset]⟩
  haveI : Algebra.FiniteType k (Algebra.adjoin k (lowerTowerGenerators S p)) := (Subalgebra.fg_iff_finiteType _).mp hfg
  haveI : IsNoetherianRing (Algebra.adjoin k (lowerTowerGenerators S p)) := Algebra.FiniteType.isNoetherianRing k _
  haveI : WfDvdMonoid (Polynomial (Algebra.adjoin k (lowerTowerGenerators S p))) := IsNoetherianRing.wfDvdMonoid
  have h1 : IsAlgebraic (IntermediateField.adjoin k (lowerTowerGenerators S p)) a := halg
  have h2 : IsAlgebraic (Algebra.adjoin k (lowerTowerGenerators S p)) a := h1.restrictScalars (Algebra.adjoin k (lowerTowerGenerators S p))
  obtain ⟨P, hP0, hPa⟩ := h2
  exact exists_irreducible_factor_aeval_eq_zero a P hP0 hPa

noncomputable def chosenLeadingCoeff (S : StrictHenselianSetting k Ω E) (p : S.extendedTower.Index) (a : Ω) : Ω := by
  classical exact
  if h : ∃ Q : Polynomial (Algebra.adjoin k (lowerTowerGenerators S p)), Irreducible Q ∧ Polynomial.aeval a Q = 0 then
    ((h.choose.leadingCoeff : Algebra.adjoin k (lowerTowerGenerators S p)) : Ω) else 1

theorem isLeadingCoeffOfIrreducible_chosenLeadingCoeff (S : StrictHenselianSetting k Ω E) : IsLeadingCoeffOfIrreducible S (chosenLeadingCoeff S) := by
  classical
  intro p a halg
  have h := exists_irreducible_over_lowerTowerGenerators S p a halg
  refine ⟨h.choose, h.choose_spec.1, h.choose_spec.2, ?_⟩
  unfold chosenLeadingCoeff
  rw [dif_pos h]

theorem chosenLeadingCoeff_mem_adjoin (S : StrictHenselianSetting k Ω E) (p : S.extendedTower.Index) (a : Ω) :
    chosenLeadingCoeff S p a ∈ Algebra.adjoin k ((S.lowerTowerField p.1.val : Set Ω) ∩
      (Set.range S.frame.valueCoord ∪ Set.range S.frame.residueCoord ∪ {v | ∃ q : S.extendedTower.Index, q.1.val < p.1.val ∧ S.extendedTower.elemAt q = v})) ∧
    chosenLeadingCoeff S p a ≠ 0 ∧ (IsAlgebraic (S.lowerTowerField p.1.val) a →
      IsIntegral (Algebra.adjoin k (Set.range S.frame.valueCoord ∪ Set.range S.frame.residueCoord ∪
        {v | ∃ q : S.extendedTower.Index, q.1.val < p.1.val ∧ S.extendedTower.elemAt q = v})) (chosenLeadingCoeff S p a * a)) := by
  classical
  have hGF : (S.lowerTowerField p.1.val : Set Ω) ∩ lowerTowerGenerators S p = lowerTowerGenerators S p :=
    Set.inter_eq_right.mpr (IntermediateField.subset_adjoin k (lowerTowerGenerators S p))
  change chosenLeadingCoeff S p a ∈ Algebra.adjoin k ((S.lowerTowerField p.1.val : Set Ω) ∩ lowerTowerGenerators S p) ∧ chosenLeadingCoeff S p a ≠ 0 ∧
    (IsAlgebraic (S.lowerTowerField p.1.val) a → IsIntegral (Algebra.adjoin k (lowerTowerGenerators S p)) (chosenLeadingCoeff S p a * a))
  rw [hGF]
  unfold chosenLeadingCoeff
  by_cases h : ∃ Q : Polynomial (Algebra.adjoin k (lowerTowerGenerators S p)), Irreducible Q ∧ Polynomial.aeval a Q = 0
  · rw [dif_pos h]
    refine ⟨(h.choose.leadingCoeff).2, ?_, fun _ => ?_⟩
    · intro h0
      have : h.choose.leadingCoeff = 0 := Subtype.ext h0
      exact h.choose_spec.1.ne_zero (Polynomial.leadingCoeff_eq_zero.mp this)
    · have hi := isIntegral_leadingCoeff_smul h.choose a h.choose_spec.2
      rwa [Algebra.smul_def] at hi
  · rw [dif_neg h]
    refine ⟨Subalgebra.one_mem _, one_ne_zero, fun halg => absurd (exists_irreducible_over_lowerTowerGenerators S p a halg) h⟩

end Foliation.AllRanks.Local.TerminalCase
