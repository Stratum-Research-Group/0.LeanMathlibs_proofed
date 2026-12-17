import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.AlgebraicIndependenceEvaluation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.ModelSeparation
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

namespace TraceNonUnitsIdeal

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem normalizedBlowup_separated {W : PointSpace k K}
    (hW : ∀ R ∈ W, ∀ R' ∈ W, ∀ O : Subalgebra k K, (∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) → Dominates O R →
      Dominates O R' → R = R') (J : IdealSheaf k K) :
    ∀ R ∈ normalizedBlowup W J, ∀ R' ∈ normalizedBlowup W J, ∀ O : Subalgebra k K, (∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) → Dominates O R →
      Dominates O R' → R = R' := by
  intro R1 h1 R2 h2 O hO d1 d2
  obtain ⟨R01, hR01, j1, hj1, h10, A1, rfl, hs1, e1⟩ := h1
  obtain ⟨R02, hR02, j2, hj2, h20, A2, rfl, hs2, e2⟩ := h2
  have h : R01 = R02 := hW R01 hR01 R02 hR02 O hO ⟨e1.1.trans d1.1, e1.2.trans d1.2⟩
    ⟨e2.1.trans d2.1, e2.2.trans d2.2⟩
  subst h
  exact le_antisymm (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.MoveInvariantSeminorm.le_of_dominates_of_mem_spec_chart hj2 hj1 h20 h10 hs2 hs1 d2 d1)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.MoveInvariantSeminorm.le_of_dominates_of_mem_spec_chart hj1 hj2 h10 h20 hs1 hs2 d1 d2)

end TraceNonUnitsIdeal

namespace AdjoinLocalization

variable {Λ KV Kh : Type u} [CommRing Λ] [Field KV] [Algebra Λ KV] [Field Kh] [Algebra Λ Kh]

theorem mul_mem_of_mem_spanIn (ι : KV →ₐ[Λ] Kh) {R₀ : Subalgebra Λ KV} {L : Subalgebra Λ Kh}
    (hRL : ∀ r ∈ R₀, ι r ∈ L) {X : Set KV} {c : Kh} (hX : ∀ x ∈ X, ι x * c ∈ L) :
    ∀ y ∈ spanIn R₀ X, ι y * c ∈ L := by
  intro y hy
  induction hy using Submodule.span_induction with
  | mem x hx => exact hX x hx
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, add_mul]; exact add_mem hx hy
  | smul a x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul, map_mul, mul_assoc]
    exact mul_mem (hRL _ a.2) hx

theorem mem_adjoin_of_isIntegral (ι : KV →ₐ[Λ] Kh) {N : ℕ} (z : Fin N → Kh) {R : Subalgebra Λ KV}
    (hR : ∀ x : KV, IsIntegral R x → x ∈ R) (hz : AlgebraicIndependent ι.toRingHom.fieldRange z)
    (hcl : Subfield.closure (Set.range ι ∪ Set.range z) = ⊤) (x : Kh)
    (hx : IsIntegral (Algebra.adjoin Λ (ι '' (R : Set KV) ∪ Set.range z)) x) :
    x ∈ Algebra.adjoin Λ (ι '' (R : Set KV) ∪ Set.range z) := by
  have h := integralClosureOfPolynomialExtension Λ KV Kh ι z R hz hcl x hx
  have e : {y : KV | IsIntegral R y} = (R : Set KV) :=
    Set.ext fun y => ⟨hR y, fun hy => (isIntegral_algebraMap (R := R) (x := ⟨y, hy⟩))⟩
  rwa [e] at h

theorem exists_prime_dominates_localizationAt (ι : KV →ₐ[Λ] Kh) {C : Subalgebra Λ Kh} {q : Ideal C} (hq : q.IsPrime)
    {Ach : Subalgebra Λ KV} (hA : ∀ a ∈ Ach, ι a ∈ localizationAt C q) :
    ∃ p₀ : Ideal Ach, p₀.IsPrime ∧ Dominates ((localizationAt C q).comap ι) (localizationAt Ach p₀) := by
  let φ : Ach →+* localizationAt C q :=
    { toFun := fun a => ⟨ι (a : KV), hA _ a.2⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun a b => Subtype.ext (by simp) }
  have hM := LiftConstOnBlowupTransfer.nonUnitsIdeal_isPrime hq
  let p₀ : Ideal Ach := (LiftConstOnBlowupTransfer.nonUnitsIdeal hq).comap φ
  have hp₀ : p₀.IsPrime := Ideal.comap_isPrime _ _
  have memp : ∀ a : Ach, a ∈ p₀ ↔ ι a ∈ nonUnitsIn (localizationAt C q) := fun a => Iff.rfl
  refine ⟨p₀, hp₀, LiftNormAndSncPrincipalTransfer.dominates_comap (fun x hx => ?_) (fun x hx => ?_)⟩
  · obtain ⟨a, b, hb, rfl⟩ := (HasUntiltCenterOfBlowupPointOfFrobeniusLiftBase.mem_localizationAt_iff hp₀).1 hx
    have hbU := LiftConstOnBlowupTransfer.isUnitIn_of_not_mem_nonUnitsIn (hA b b.2) (fun h => hb ((memp b).2 h))
    rw [map_div₀, div_eq_mul_inv]
    exact mul_mem (hA a a.2) hbU.2.2
  · obtain ⟨a, b, hb, rfl⟩ := (HasUntiltCenterOfBlowupPointOfFrobeniusLiftBase.mem_localizationAt_iff hp₀).1 hx.1
    have ha : a ∈ p₀ := (LiftConstOnBlowupTransfer.div_mem_nonUnitsIn_iff hp₀ a b hb).1 hx
    have hbU := LiftConstOnBlowupTransfer.isUnitIn_of_not_mem_nonUnitsIn (hA b b.2) (fun h => hb ((memp b).2 h))
    rw [map_div₀, div_eq_inv_mul]
    exact LiftConstOnBlowupTransfer.mul_mem_nonUnitsIn hq hbU.2.2 ((memp a).1 ha)

theorem adjoin_inv_le_of_inv_mem [Algebra KV Kh] [IsScalarTower Λ KV Kh] (ι : KV →ₐ[Λ] Kh) (hι : ∀ x, algebraMap KV Kh x = ι x)
    {Ach : Subalgebra Λ KV} {e₁ e₂ : ℕ} {z : Fin (e₁ + e₂) → Kh} {h : Kh} {M : Subalgebra Λ Kh}
    (hA : ∀ a ∈ Ach, ι a ∈ M) (hz : ∀ i, z i ∈ M)
    (hinv : ∀ y ∈ M, y⁻¹ ∈ Algebra.adjoin Λ ((mapToExtensionField (K' := Kh) Ach : Set Kh) ∪ Set.range z ∪
      {x | ∃ i : Fin e₁, x = (z (Fin.castAdd e₂ i))⁻¹} ∪ {h⁻¹}) → y⁻¹ ∈ M)
    (hh : h ∈ Algebra.adjoin Λ ((mapToExtensionField (K' := Kh) Ach : Set Kh) ∪ Set.range z ∪
      {x | ∃ i : Fin e₁, x = (z (Fin.castAdd e₂ i))⁻¹})) :
    Algebra.adjoin Λ ((mapToExtensionField (K' := Kh) Ach : Set Kh) ∪ Set.range z ∪
      {x | ∃ i : Fin e₁, x = (z (Fin.castAdd e₂ i))⁻¹} ∪ {h⁻¹}) ≤ M := by
  have hU : ∀ y ∈ (mapToExtensionField (K' := Kh) Ach : Set Kh), y ∈ M := by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := Subalgebra.mem_map.1 hy
    rw [IsScalarTower.toAlgHom_apply, hι]
    exact hA a ha
  have hZ : ∀ i : Fin e₁, (z (Fin.castAdd e₂ i))⁻¹ ∈ M := fun i =>
    hinv _ (hz _) (Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩)))
  have hD : Algebra.adjoin Λ ((mapToExtensionField (K' := Kh) Ach : Set Kh) ∪ Set.range z ∪
      {x | ∃ i : Fin e₁, x = (z (Fin.castAdd e₂ i))⁻¹}) ≤ M := by
    refine Algebra.adjoin_le ?_
    rintro y ((hy | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact hU y hy
    · exact hz i
    · exact hZ i
  refine Algebra.adjoin_le ?_
  rintro y (((hy | ⟨i, rfl⟩) | ⟨i, rfl⟩) | rfl)
  · exact hU y hy
  · exact hz i
  · exact hZ i
  · exact hinv _ (hD hh) (Algebra.subset_adjoin (Or.inr rfl))

end AdjoinLocalization

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization
