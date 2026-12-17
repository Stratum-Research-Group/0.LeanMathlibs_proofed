import Desingularization.LogResolution.MonomialFactorization.MonomialFactorization
import Desingularization.MaximalIdealGenerators.CotangentSpanGenerators
import Mathlib
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.CotangentParameters
section
open IsLocalRing

universe u

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.cotangent_image_range {A : Type u} [CommRing A] [IsLocalRing A] {J : Type*} (u : J → A)
    (hu : ∀ j, u j ∈ maximalIdeal A) :
    (maximalIdeal A).toCotangent '' {z : maximalIdeal A | (z : A) ∈ Set.range u} =
      Set.range (fun j => (maximalIdeal A).toCotangent ⟨u j, hu j⟩) := by
  ext x
  constructor
  · rintro ⟨⟨z, hz⟩, ⟨j, hj⟩, rfl⟩
    refine ⟨j, ?_⟩
    simp only at hj
    subst hj
    rfl
  · rintro ⟨j, rfl⟩
    exact ⟨⟨u j, hu j⟩, ⟨j, rfl⟩, rfl⟩

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.span_eq_maximalIdeal_iff_cotangent {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] {J : Type*} (u : J → A)
    (hu : ∀ j, u j ∈ maximalIdeal A) :
    Ideal.span (Set.range u) = maximalIdeal A ↔
      Submodule.span (ResidueField A) (Set.range (fun j => (maximalIdeal A).toCotangent ⟨u j, hu j⟩)) = ⊤ := by
  rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.cotangent_image_range u hu]
  exact _root_.Desingularization.Families.CotangentGenerators.span_eq_maximalIdeal_iff_span_toCotangent_eq_top _ (by rintro _ ⟨j, rfl⟩; exact hu j)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.exists_regularParameters_extending {A : Type u} [CommRing A] [IsRegularLocalRing A] {ι : Type*} (v : ι → A)
    (hv : ∀ i, v i ∈ maximalIdeal A) (hspan : Ideal.span (Set.range v) = maximalIdeal A) {s : ℕ}
    (e : Fin s → ι)
    (he : LinearIndependent (ResidueField A) (fun i => (maximalIdeal A).toCotangent ⟨v (e i), hv (e i)⟩)) :
    ∃ (d : ℕ) (t : Fin d → ι) (σ : Fin s → Fin d), Function.Injective σ ∧ (∀ i, t (σ i) = e i) ∧
      Ideal.span (Set.range (fun j => v (t j))) = maximalIdeal A ∧ ringKrullDim A = d := by
  classical
  set w : ι → CotangentSpace A := fun i => (maximalIdeal A).toCotangent ⟨v i, hv i⟩ with hw
  have he' : LinearIndependent (ResidueField A) (w ∘ e) := he
  have hinj : Function.Injective e := he'.injective.of_comp
  have hs : LinearIndepOn (ResidueField A) w (Set.range e) := (linearIndepOn_range_iff hinj w).mpr he'
  obtain ⟨b, -, heb, hwb, hlib⟩ := exists_linearIndepOn_extension hs (Set.subset_univ _)
  have hfin : Finite b := hlib.finite
  obtain ⟨d, ⟨f⟩⟩ := Finite.exists_equiv_fin b
  let t : Fin d → ι := fun j => (f.symm j : ι)
  have hli : LinearIndependent (ResidueField A) (fun j => w (t j)) := hlib.comp f.symm f.symm.injective
  have hrange : Set.range (fun j => w (t j)) = w '' b := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨_, (f.symm j).2, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨f ⟨y, hy⟩, by simp [t]⟩
  have htop : Submodule.span (ResidueField A) (Set.range (fun j => w (t j))) = ⊤ := by
    have h1 : Submodule.span (ResidueField A) (Set.range w) = ⊤ := (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.span_eq_maximalIdeal_iff_cotangent v hv).mp hspan
    rw [eq_top_iff, ← h1, Submodule.span_le, hrange]
    rintro _ ⟨i, rfl⟩
    exact hwb (Set.mem_image_of_mem w (Set.mem_univ i))
  have hfr : Module.finrank (ResidueField A) (CotangentSpace A) = d := by
    have := finrank_span_eq_card hli
    rw [htop, finrank_top, Fintype.card_fin] at this
    exact this
  refine ⟨d, t, fun i => f ⟨e i, heb ⟨i, rfl⟩⟩, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have := congrArg Subtype.val (f.injective hij)
    exact hinj this
  · intro i
    simp [t]
  · exact (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.span_eq_maximalIdeal_iff_cotangent (fun j => v (t j)) (fun j => hv (t j))).mpr htop
  · have h := (IsRegularLocalRing.iff_finrank_cotangentSpace A).mp inferInstance
    rw [hfr] at h
    exact h.symm

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.CotangentParameters
