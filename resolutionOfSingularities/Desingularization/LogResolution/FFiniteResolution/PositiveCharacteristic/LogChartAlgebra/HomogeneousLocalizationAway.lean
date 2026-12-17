import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.RadicalPowerContainment
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ChartGradings
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Submodule
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem le_localizationAway (A : Subalgebra k K) (f : K) : A ≤ localizationAway A f :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem inv_mem_localizationAway_mul {A : Subalgebra k K} {a g : K} (ha0 : a ≠ 0) (hg : g ∈ A) (hg0 : g ≠ 0) :
    a⁻¹ ∈ localizationAway A (a * g) := by
  have e : a⁻¹ = g * (a * g)⁻¹ := by field_simp
  rw [e]
  exact mul_mem (le_localizationAway A _ hg) (Algebra.subset_adjoin (Or.inr rfl))

theorem localizationAway_le_localizationAway_mul {A : Subalgebra k K} {f₁ f₂ : K} (h1 : f₁ ≠ 0) (h2 : f₂ ∈ A) (h20 : f₂ ≠ 0) :
    localizationAway A f₁ ≤ localizationAway A (f₁ * f₂) := by
  unfold localizationAway
  rw [Algebra.adjoin_le_iff]
  rintro x (hx | hx)
  · exact le_localizationAway A _ hx
  · rw [Set.mem_singleton_iff] at hx
    rw [hx]
    exact inv_mem_localizationAway_mul h1 h2 h20

theorem mem_spanIn_of_mul_mem {R : Subalgebra k K} {X : Set K} {b x : K} (hb0 : b ≠ 0) (hbi : b⁻¹ ∈ R)
    (h : b * x ∈ spanIn R X) : x ∈ spanIn R X := by
  have := Submodule.smul_mem (span R X) (⟨b⁻¹, hbi⟩ : R) h
  have e : ((⟨b⁻¹, hbi⟩ : R) • (b * x) : K) = x := by
    show b⁻¹ * (b * x) = x
    rw [inv_mul_cancel_left₀ hb0]
  rw [e] at this
  exact this

theorem isUnitIn_prod {R : Subalgebra k K} (T : Finset K) (b : K → K) (h : ∀ t ∈ T, IsUnitIn R (b t)) :
    IsUnitIn R (∏ t ∈ T, b t) :=
  Finset.prod_induction b (IsUnitIn R)
    (fun x y hx hy => ⟨mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by
      rw [mul_inv]; exact mul_mem hx.2.2 hy.2.2⟩)
    ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩ h

theorem isHomogeneous_prod {j} (G : TorusGrading k K j) (T : Finset K) (b : K → K) (h : ∀ t ∈ T, IsHomogeneous G (b t)) :
    IsHomogeneous G (∏ t ∈ T, b t) :=
  Finset.prod_induction b (IsHomogeneous G)
    (fun x y ⟨l, hx⟩ ⟨l', hy⟩ => ⟨l + l', G.mul l l' x y hx hy⟩) ⟨0, G.one⟩ h

theorem isHomogeneous_inv {j} {G : TorusGrading k K j} {f : K} (h : IsHomogeneous G f) : IsHomogeneous G f⁻¹ := by
  obtain ⟨l, hl⟩ := h
  exact ⟨-l, G.inv l f hl⟩

theorem prod_mem_isUnitIn_and_mem_spanIn_of_le {A R : Subalgebra k K} (T : Finset K) (b : K → K) (X : Set K)
    (hb : ∀ t ∈ T, b t ∈ A ∧ IsUnitIn R (b t) ∧ b t * t ∈ spanIn A X) :
    (∏ t ∈ T, b t) ∈ A ∧ IsUnitIn R (∏ t ∈ T, b t) ∧
      ∀ R' : Subalgebra k K, localizationAway A (∏ t ∈ T, b t) ≤ R' → ∀ t ∈ T, t ∈ spanIn R' X := by
  classical
  refine ⟨prod_mem fun t ht => (hb t ht).1, isUnitIn_prod T b fun t ht => (hb t ht).2.1,
    fun R' hR' t ht => ?_⟩
  have e := (Finset.mul_prod_erase T b ht).symm
  have hg : (∏ t' ∈ T.erase t, b t') ∈ A :=
    prod_mem fun t' ht' => (hb t' (Finset.mem_of_mem_erase ht')).1
  have hg0 : (∏ t' ∈ T.erase t, b t') ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun t' ht' => (hb t' (Finset.mem_of_mem_erase ht')).2.1.2.1
  have hb0 : b t ≠ 0 := (hb t ht).2.1.2.1
  have hinv : (b t)⁻¹ ∈ R' := hR' (by rw [e]; exact inv_mem_localizationAway_mul hb0 hg hg0)
  refine mem_spanIn_of_mul_mem hb0 hinv ?_
  exact spanIn_subset_spanIn_of_le ((le_localizationAway A _).trans hR') (subset_spanIn R' X) (hb t ht).2.2

theorem isAffineChart_localizationAway_and_spec_subset (hB : SubalgebraSpecProperties k) {W : BirationalSpace k K} {A R : Subalgebra k K} (hA : IsAffineChart A)
    (hAW : spec A ⊆ W)
    (hRA : R ∈ spec A) {f : K} (hf : f ∈ A) (hfU : IsUnitIn R f) (P : Subalgebra k K → Prop)
    (hP : ∀ R' ∈ spec A, localizationAway A f ≤ R' → P R') :
    IsAffineChart (localizationAway A f) ∧ R ∈ spec (localizationAway A f) ∧ spec (localizationAway A f) ⊆ {R ∈ W | P R} := by
  obtain ⟨hc, hsp⟩ := hB.away_chart hA hf hfU.2.1
  refine ⟨hc, by rw [hsp]; exact ⟨hRA, hfU⟩, fun R' hR' => ?_⟩
  have hR'A : R' ∈ spec A := by
    rw [hsp] at hR'
    exact hR'.1
  exact ⟨hAW hR'A, hP R' hR'A (le_of_mem_spec hR')⟩

theorem isHomogeneousSubalgebra_localizationAway (hG : GradedSubalgebraProperties k) {j} {G : TorusGrading k K j} {A : Subalgebra k K} (hGA : G.IsGradedSubalgebra A)
    {f : K} (hf : IsHomogeneous G f) :
    G.IsGradedSubalgebra (localizationAway A f) :=
  hG.adjoin hGA fun g hg => by
    rw [Set.mem_singleton_iff] at hg
    rw [hg]
    exact isHomogeneous_inv hf

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ChartGradings
