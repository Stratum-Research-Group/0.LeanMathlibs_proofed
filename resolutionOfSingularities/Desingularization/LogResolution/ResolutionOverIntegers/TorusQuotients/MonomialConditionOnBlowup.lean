import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.GermBaseDefs
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CommonCentersOfLogBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.PrincipalAtCenter
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.RatioLevelIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientLogRegularity
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PrincipalPullbackProducts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.InvariantMonomialIdeal Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PrincipalAtCenter
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {j : ℕ}

theorem monomialCondition_iff_on_blowup (F : EquivariantBoundaryVariety k K j) (I J : IdealSheaf k K) (w : LocalSeminorm k K) : IsSeenMonomiallyAt F I J w ↔ IsMonomiallyBoundedOn F (normalizedBlowup F.X I) J w := by
  constructor
  · rintro ⟨R, ⟨hR, hg⟩, c, h⟩
    exact ⟨R, hR, hg, c, h⟩
  · rintro ⟨R, hR, hg, c, h⟩
    exact ⟨R, ⟨hR, hg⟩, c, h⟩

theorem monomialConditionOn_mono {F : EquivariantBoundaryVariety k K j} {V V' : PointSpace k K} (h : V ⊆ V') {J : IdealSheaf k K} {w : LocalSeminorm k K}
    (hp : IsMonomiallyBoundedOn F V J w) : IsMonomiallyBoundedOn F V' J w := by
  obtain ⟨R, hR, rest⟩ := hp
  exact ⟨R, h hR, rest⟩

theorem exists_boundaryMonoid_generators_of_dominates (hI : IdealSheafProperties k) (hP : ValuativePointProperties k) [FaithfulSMul k K] {F : EquivariantBoundaryVariety k K j} {J : IdealSheaf k K} {w : LocalSeminorm k K}
    {R₀ R₁ Rx : Subalgebra k K} (hRx : Rx ∈ F.X) (hd0 : Dominates R₀ Rx) (hd : Dominates R₁ R₀)
    (c₁ : w.IsCentredAt R₁) (hT : ∃ T : Finset K, (↑T : Set K) ⊆ boundaryMonoid (pullback F.X F.π) R₀ ∧
      pullback F.X J R₀ ⊆ spanIn R₀ ↑T ∧ ∀ m ∈ T, w.v m ≤ idealNorm F.X J w) :
    ∃ T : Finset K, (↑T : Set K) ⊆ boundaryMonoid (pullback F.X F.π) R₁ ∧
      pullback F.X J R₁ ⊆ spanIn R₁ ↑T ∧ ∀ m ∈ T, w.v m ≤ idealNorm F.X J w := by
  have c₀ : w.IsCentredAt R₀ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.isCentredAt_of_dominates c₁ hd
  have hd1 : Dominates R₁ Rx := dominates_trans hd hd0
  have e₁ : pullback F.X J R₁ = spanIn R₁ (J Rx) := hI.pull_at F.var hRx (hP.cen_loc c₁) hd1
  have e₀ : pullback F.X J R₀ = spanIn R₀ (J Rx) := hI.pull_at F.var hRx (hP.cen_loc c₀) hd0
  have p₁ : pullback F.X F.π R₁ = spanIn R₁ (F.π Rx) := hI.pull_at F.var hRx (hP.cen_loc c₁) hd1
  have p₀ : pullback F.X F.π R₀ = spanIn R₀ (F.π Rx) := hI.pull_at F.var hRx (hP.cen_loc c₀) hd0
  obtain ⟨T, hTm, hJT, hTv⟩ := hT
  refine ⟨T, ?_, ?_, hTv⟩
  · intro m hm
    obtain ⟨hmR, hm0, hrad⟩ := hTm hm
    refine ⟨hd.1 hmR, hm0, ?_⟩
    rw [p₁]
    apply spanIn_subset_radical_of_subset (hd.1 hmR)
    intro f hf
    have hf' : f ∈ pullback F.X F.π R₀ := by
      rw [p₀]
      exact subset_spanIn hf
    exact mem_radical_of_le hd.1 (hrad hf')
  · rw [e₁]
    apply spanIn_subset_spanIn_of_subset
    intro f hf
    have hf' : f ∈ pullback F.X J R₀ := by
      rw [e₀]
      exact subset_spanIn hf
    exact spanIn_subset_spanIn_of_le hd.1 (hJT hf')

theorem sum_mem_and_localSeminorm_sum_lt_one {R : Subalgebra k K} {w : LocalSeminorm k K} (c : w.IsCentredAt R) {ι : Type*} (s : Finset ι) (f : ι → K)
    (hf : ∀ i ∈ s, f i ∈ R) (hlt : ∀ i ∈ s, w.v (f i) < 1) : (∑ i ∈ s, f i) ∈ R ∧ w.v (∑ i ∈ s, f i) < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨R.zero_mem, by rw [MonomialBoundedness.toFun_zero]; norm_num⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    obtain ⟨h1, h2⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hlt i (Finset.mem_insert_of_mem hi))
    refine ⟨R.add_mem hfa h1, ?_⟩
    calc w.v (f a + ∑ i ∈ s, f i) ≤ max (w.v (f a)) (w.v (∑ i ∈ s, f i)) := w.add _ (c.1 hfa) _ (c.1 h1)
      _ < 1 := max_lt (hlt a (Finset.mem_insert_self a s)) h2

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {j : ℕ}

theorem exists_eq_spanIn_singleton_of_principal_mul {R : Subalgebra k K} {w : LocalSeminorm k K} (c : w.IsCentredAt R) {P Q : Set K}
    (hP : spanIn R P = P) {y₀ : K} (hy₀ : y₀ ∈ Q) (hy0 : y₀ ≠ 0) {g : K}
    (hg : spanIn R {f | ∃ a ∈ P, ∃ b ∈ Q, f = a * b} = spanIn R {g}) : ∃ x, P = spanIn R {x} := by
  have hPsub : ∀ {x y}, x ∈ P → y ∈ Q → x * y ∈ spanIn R {g} := fun hx hy => by
    rw [← hg]
    exact subset_spanIn ⟨_, hx, _, hy, rfl⟩
  by_cases hg0 : g = 0
  · refine ⟨0, Set.Subset.antisymm (fun x hx => ?_) (fun x hx => ?_)⟩
    · obtain ⟨r, -, e⟩ := mem_spanIn_singleton_iff.1 (hPsub hx hy₀)
      rw [hg0, mul_zero] at e
      rcases mul_eq_zero.1 e with h | h
      · rw [h]
        exact subset_spanIn (Set.mem_singleton 0)
      · exact absurd h hy0
    · obtain ⟨r, -, e⟩ := mem_spanIn_singleton_iff.1 hx
      rw [e, mul_zero, ← hP]
      exact (Submodule.span R P).zero_mem
  · have hgm : g ∈ spanIn R {f | ∃ a ∈ P, ∃ b ∈ Q, f = a * b} := by
      rw [hg]
      exact subset_spanIn (Set.mem_singleton g)
    obtain ⟨n, cc, z, hsum⟩ := Submodule.mem_span_set'.1 (show g ∈ Submodule.span R _ from hgm)
    have hz : ∀ i, ∃ d ∈ R, (z i : K) = d * g := fun i =>
      mem_spanIn_singleton_iff.1 (by rw [← hg]; exact subset_spanIn (z i).2)
    choose d hdR hd using hz
    have hone : ∑ i, (cc i : K) * d i = 1 := by
      have hmul : (∑ i, (cc i : K) * d i) * g = 1 * g := by
        rw [one_mul, Finset.sum_mul]
        conv_rhs => rw [← hsum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Subalgebra.smul_def, smul_eq_mul, hd i, mul_assoc]
      exact mul_right_cancel₀ hg0 hmul
    have hex : ∃ i, IsUnitIn R ((cc i : K) * d i) := by
      by_contra hno
      push Not at hno
      have hlt := (sum_mem_and_localSeminorm_sum_lt_one c Finset.univ (fun i => (cc i : K) * d i)
        (fun i _ => R.mul_mem (cc i).2 (hdR i))
        (fun i _ => ((c.2 _ (R.mul_mem (cc i).2 (hdR i))).2).2 (hno i))).2
      rw [hone, w.one] at hlt
      exact lt_irrefl _ hlt
    obtain ⟨i, hu⟩ := hex
    have hc0 : (cc i : K) ≠ 0 := fun h => hu.2.1 (by rw [h, zero_mul])
    have hd0 : d i ≠ 0 := fun h => hu.2.1 (by rw [h, mul_zero])
    have hdinv : (d i)⁻¹ ∈ R := by
      have e : (d i)⁻¹ = (cc i : K) * ((cc i : K) * d i)⁻¹ := by
        rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
      rw [e]
      exact R.mul_mem (cc i).2 hu.2.2
    obtain ⟨a0, ha0, b0, hb0, hz0⟩ := (z i).2
    have hab : a0 * b0 = d i * g := by
      rw [← hz0]
      exact hd i
    have hb00 : b0 ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hab
      exact (mul_ne_zero hd0 hg0) hab.symm
    refine ⟨a0, Set.Subset.antisymm (fun x hx => ?_) ?_⟩
    · obtain ⟨e, heR, he⟩ := mem_spanIn_singleton_iff.1 (hPsub hx hb0)
      refine mem_spanIn_singleton_iff.2 ⟨e * (d i)⁻¹, R.mul_mem heR hdinv, ?_⟩
      have hgx : g = (d i)⁻¹ * (a0 * b0) := by
        rw [hab, ← mul_assoc, inv_mul_cancel₀ hd0, one_mul]
      have hxb : x * b0 = (e * (d i)⁻¹ * a0) * b0 := by
        rw [he, hgx]
        ring
      exact mul_right_cancel₀ hb00 hxb
    · rw [← hP]
      exact spanIn_mono (Set.singleton_subset_iff.2 ha0)

theorem principal_pullback_of_principal_pullback_mul (hI : IdealSheafProperties k) (hP : ValuativePointProperties k) [FaithfulSMul k K] {F : EquivariantBoundaryVariety k K j} {a b : IdealSheaf k K}
    {R Rx : Subalgebra k K} {w : LocalSeminorm k K} (c : w.IsCentredAt R) (hRx : Rx ∈ F.X) (hd : Dominates R Rx)
    (ha : IsCoherentIdeal F.X a) (hb : IsCoherentIdeal F.X b) (h : IsPrincipalAt (pullback F.X (idealMul a b)) R) :
    IsPrincipalAt (pullback F.X a) R ∧ IsPrincipalAt (pullback F.X b) R := by
  have hl := hP.cen_loc c
  have e := (hI.pull_ops (I := a) (J := b) F.var hl ⟨Rx, hRx, hd⟩).1
  obtain ⟨g, hg⟩ := h
  rw [e] at hg
  have hPs : ∀ J : IdealSheaf k K, IsCoherentIdeal F.X J → spanIn R (pullback F.X J R) = pullback F.X J R ∧ pullback F.X J R ⊆ R ∧
      ∃ y ∈ pullback F.X J R, y ≠ 0 := by
    intro J hJ
    have eJ : pullback F.X J R = spanIn R (J Rx) := hI.pull_at F.var hRx hl hd
    obtain ⟨S, -, -, ⟨f, hfS, hf0⟩, hS⟩ := exists_finite_spanIn_eq_of_isCoherentIdeal F.var hJ hRx
    refine ⟨by rw [eJ, spanIn_spanIn],
      by rw [eJ]; exact spanIn_subset_of_subset (fun x hx => hd.1 (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.subset_of_isCoherentIdeal F.var hJ hRx hx)), f, ?_, hf0⟩
    rw [eJ]
    exact subset_spanIn (by rw [hS]; exact subset_spanIn hfS)
  obtain ⟨haS, haR, ya, hya, hya0⟩ := hPs a ha
  obtain ⟨hbS, hbR, yb, hyb, hyb0⟩ := hPs b hb
  refine ⟨exists_eq_spanIn_singleton_of_principal_mul c haS hyb hyb0 (g := g) hg, exists_eq_spanIn_singleton_of_principal_mul c hbS hya hya0 (g := g) ?_⟩
  rw [← hg]
  congr 1
  ext f
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨y, hy, x, hx, mul_comm _ _⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨y, hy, x, hx, mul_comm _ _⟩

end

section
variable {k : Type u} [CommRing k] {K K' : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] [Field K']
  [Algebra k K'] [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K']

theorem isLocalRing_of_mem_isNormalVariety (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) {W : PointSpace k K'} (hW : IsNormalVariety W) {R : Subalgebra k K'} (hR : R ∈ W) :
    IsLocalSubalgebra R := by
  obtain ⟨A, -, hRA, -⟩ := ToricResolution.SimplicialReduction.exists_isNormalAffineChart_mem_spec_subset hW hR
  exact (hB.spec_iff.mp hRA).1

theorem isGeneratedByBoundaryMonomial_self_of_principal {π : IdealSheaf k K'} {R : Subalgebra k K'} (hπ : π R ⊆ R) (hne : ∃ f ∈ π R, f ≠ 0)
    (h : IsPrincipalAt π R) : IsMonomialIdealAt π π R := by
  obtain ⟨g, hg⟩ := h
  have hgπ : g ∈ π R := by
    rw [hg]
    exact subset_spanIn (Set.mem_singleton g)
  have hg0 : g ≠ 0 := by
    rintro rfl
    obtain ⟨f, hf, hf0⟩ := hne
    rw [hg] at hf
    obtain ⟨a, -, ha⟩ := mem_spanIn_singleton_iff.1 hf
    exact hf0 (by rw [ha, mul_zero])
  have hgM : g ∈ boundaryMonoid π R := ⟨hπ hgπ, hg0, fun x hx => ⟨hπ hx, 1, by rw [pow_one, ← hg]; exact hx⟩⟩
  show π R = spanIn R (π R ∩ boundaryMonoid π R)
  apply Set.Subset.antisymm
  · conv_lhs => rw [hg]
    exact spanIn_mono (Set.singleton_subset_iff.2 ⟨hgπ, hgM⟩)
  · conv_rhs => rw [hg]
    rw [← spanIn_spanIn (S := {g}), ← hg]
    exact spanIn_mono Set.inter_subset_left

theorem pullback_boundaryIdeal_principal_of_dominates (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) {F₀ : EquivariantBoundaryVariety k K 0} {l : ℕ}
    (hsnc : ∀ R ∈ F₀.X, IsPrincipalAt F₀.π R) (X' : FrameOverBase F₀ l K') {R Rx : Subalgebra k K'} (hRx : Rx ∈ X'.F.X)
    (hl : IsLocalSubalgebra R) (hd : Dominates R Rx) : IsPrincipalAt (pullback X'.F.X X'.F.π) R := by
  show ∃ g, _ = _
  rw [hI.pull_at X'.F.var hRx hl hd, X'.piEq Rx hRx]
  obtain ⟨A₀, -, hRA₀, -⟩ := ToricResolution.SimplicialReduction.exists_isNormalAffineChart_mem_spec_subset X'.F.var hRx
  have hl₀ : IsLocalSubalgebra (comapBase (K := K) Rx) := CubeExtension.isLocalSubalgebra_comapBase (hB.spec_iff.mp hRA₀).1
  obtain ⟨g, hg⟩ := TorusQuotientPullbackPrincipal.exists_pullToExtension_eq_spanIn_singleton hV F₀.var hsnc hl₀
  exact ⟨g, by rw [hg, RatioLevelIdeal.spanIn_spanIn_of_le hd.1]⟩

theorem pullback_boundaryIdeal_principal_monomial_of_isModel (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hM : ModelProperties k) {F₀ : EquivariantBoundaryVariety k K 0} {l : ℕ}
    (hsnc : ∀ R ∈ F₀.X, IsPrincipalAt F₀.π R) (X' : FrameOverBase F₀ l K') {W : PointSpace k K'} (hW : X'.F.IsBlowupModel W)
    {R : Subalgebra k K'} (hR : R ∈ W) :
    IsPrincipalAt (pullback X'.F.X X'.F.π) R ∧ IsMonomialIdealAt (pullback X'.F.X X'.F.π) (pullback X'.F.X X'.F.π) R := by
  obtain ⟨Rx, hRx, hd⟩ := exists_dominates_mem_space_of_isBlowupModel hM hW hR
  have hl := isLocalRing_of_mem_isNormalVariety hB (hM.var hW).1 hR
  have hp := pullback_boundaryIdeal_principal_of_dominates hB hV hI hsnc X' hRx hl hd
  refine ⟨hp, isGeneratedByBoundaryMonomial_self_of_principal ?_ ?_ hp⟩
  · rw [hI.pull_at X'.F.var hRx hl hd]
    exact spanIn_subset_of_subset (fun x hx => hd.1 (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.subset_of_isCoherentIdeal X'.F.var X'.F.idl hRx hx))
  · obtain ⟨S, -, -, ⟨f, hfS, hf0⟩, hS⟩ := exists_finite_spanIn_eq_of_isCoherentIdeal X'.F.var X'.F.idl hRx
    refine ⟨f, ?_, hf0⟩
    rw [hI.pull_at X'.F.var hRx hl hd]
    exact subset_spanIn (by rw [hS]; exact subset_spanIn hfS)
end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PrincipalPullbackProducts
