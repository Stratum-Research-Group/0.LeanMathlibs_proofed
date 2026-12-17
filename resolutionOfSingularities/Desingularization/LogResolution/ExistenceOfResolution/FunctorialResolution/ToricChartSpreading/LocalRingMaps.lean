import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.BasicLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.LocalRingMaps

section
universe u

section
variable {k K₀ K : Type u} [CommRing k] [Field K₀] [Field K] [Algebra k K₀] [Algebra k K]
  (φ : K₀ →ₐ[k] K)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.map_mem_map_iff {R₀ : Subalgebra k K₀} {x : K₀} : φ x ∈ R₀.map φ ↔ x ∈ R₀ := by
  constructor
  · rintro ⟨y, hy, hxy⟩; rwa [φ.toRingHom.injective hxy] at hy
  · intro hx; exact ⟨x, hx, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.image_span_map (R₀ : Subalgebra k K₀) (S : Set K₀) :
    φ '' _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R₀ S = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn (R₀.map φ) (φ '' S) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn at hx ⊢
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero => simp
    | add x y _ _ a b => rw [map_add]; exact add_mem a b
    | smul r x _ a =>
      let r' : R₀.map φ := ⟨φ r, Subalgebra.mem_map.2 ⟨r, r.2, rfl⟩⟩
      have : φ (r • x) = r' • φ x := map_mul φ (r : K₀) x
      rw [this]; exact Submodule.smul_mem _ _ a
  · intro hy
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn at hy
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨x, hx, rfl⟩ := hy; exact ⟨x, Submodule.subset_span hx, rfl⟩
    | zero => exact ⟨0, zero_mem _, map_zero φ⟩
    | add x y _ _ a b =>
      obtain ⟨a, ha, rfl⟩ := a; obtain ⟨b, hb, rfl⟩ := b
      exact ⟨a + b, add_mem ha hb, map_add φ a b⟩
    | smul r y _ a =>
      obtain ⟨a, ha, rfl⟩ := a
      obtain ⟨r, hr⟩ := r
      obtain ⟨r₀, hr₀, hr₁⟩ := Subalgebra.mem_map.1 hr
      subst hr₁
      exact ⟨(⟨r₀, hr₀⟩ : R₀) • a, Submodule.smul_mem _ _ ha, map_mul φ r₀ a⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.map_mem_radical_map_iff (R₀ : Subalgebra k K₀) (S : Set K₀) (x : K₀) :
    φ x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn (R₀.map φ) (φ '' S) ↔ x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn R₀ S := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn
  simp only [Set.mem_ofPred_eq, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.map_mem_map_iff]
  refine and_congr Iff.rfl (exists_congr fun n => ?_)
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.image_span_map, ← map_pow]
  exact ⟨fun ⟨y, hy, h⟩ => by rwa [φ.toRingHom.injective h] at hy, fun h => ⟨_, h, rfl⟩⟩

variable {φ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.map_localizationAtPrime (hφ : Function.Injective φ) (A₀ : Subalgebra k K₀) (P : Ideal A₀) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A₀ P).map φ =
      _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt (A₀.map φ) (P.comap (Subalgebra.equivMapOfInjective A₀ φ hφ).symm.toRingEquiv.toRingHom) := by
  set ψ := Subalgebra.equivMapOfInjective A₀ φ hφ
  have hψ : ∀ a : A₀, ((ψ a : A₀.map φ) : K) = φ a := fun _ => rfl
  have hψ' : ∀ b : A₀.map φ, φ (ψ.symm b) = b := fun b => by rw [← hψ, ψ.apply_symm_apply]
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt
  rw [AlgHom.map_adjoin]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_union, SetLike.mem_coe, Set.mem_ofPred_eq, Ideal.mem_comap]
  constructor
  · rintro ⟨y, hy | ⟨b, hb, rfl⟩, rfl⟩
    · exact Or.inl ⟨y, hy, rfl⟩
    · refine Or.inr ⟨ψ b, ?_, ?_⟩
      · change ψ.symm (ψ b) ∉ P; rwa [ψ.symm_apply_apply]
      · rw [map_inv₀, hψ]
  · rintro (⟨y, hy, rfl⟩ | ⟨b, hb, rfl⟩)
    · exact ⟨y, Or.inl hy, rfl⟩
    · exact ⟨((ψ.symm b : A₀) : K₀)⁻¹, Or.inr ⟨ψ.symm b, hb, rfl⟩, by rw [map_inv₀, hψ']⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.map_mem_localRings (hφ : Function.Injective φ) {A₀ R₀ : Subalgebra k K₀} (h : R₀ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A₀) :
    R₀.map φ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (A₀.map φ) := by
  obtain ⟨P, hP, rfl⟩ := h
  exact ⟨_, Ideal.comap_isPrime _ P, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.map_localizationAtPrime hφ A₀ P⟩

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.LocalRingMaps
