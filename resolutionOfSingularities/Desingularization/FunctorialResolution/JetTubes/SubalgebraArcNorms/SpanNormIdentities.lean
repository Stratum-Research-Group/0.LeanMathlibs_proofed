import Desingularization.FunctorialResolution.JetTubes.SubalgebraArcNorms.SubalgebraNorms
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.SemistableReduction.BallPresentations

noncomputable section

namespace SubalgebraArcNorms

variable {κ : Type u} [Field κ]

theorem norm_eq_sSup_of_pointwise {k A : Type u} [Field k] [Algebra k κ] [CommRing A] [Algebra k A] {T : A} (P : HahnArc k κ A T)
    (S : Set A) (F : A → ℝ) (h : ∀ a, hahnNorm (P.toAlgHom a) = F a) : supNorm P S = sSup (F '' S) := by
  simp only [supNorm, h]

theorem norm_pow (x : HahnRing κ) (n : ℕ) : hahnNorm (x ^ n) = hahnNorm x ^ n := by
  induction n with
  | zero => simp [HahnNorm.hahnNorm_one]
  | succ n ih => rw [pow_succ, pow_succ, HahnNorm.hahnNorm_mul, ih]

theorem norm_pow_subalgebra {k L : Type u} [Field k] [Algebra k κ] [CommRing L] [Algebra k L] {R : Subalgebra k L}
    (θ : R →ₐ[k] HahnRing κ) {t : L} (ht : t ∈ R) (M : ℕ) : hahnNorm (θ ⟨t ^ M, pow_mem ht M⟩) = hahnNorm (θ ⟨t, ht⟩) ^ M := by
  rw [show (⟨t ^ M, pow_mem ht M⟩ : R) = ⟨t, ht⟩ ^ M from Subtype.ext (by simp), map_pow, norm_pow]

theorem subNorm_mul {k L : Type u} [Field k] [Algebra k κ] [CommRing L] [Algebra k L] {R : Subalgebra k L}
    (θ : R →ₐ[k] HahnRing κ) {t x : L} (ht : t ∈ R) (hx : x ∈ R) :
    subNorm R θ.toRingHom (t * x) = hahnNorm (θ ⟨t, ht⟩) * subNorm R θ.toRingHom x := by
  rw [subNorm_algHom_apply θ (mul_mem ht hx), subNorm_algHom_apply θ hx,
    show (⟨t * x, mul_mem ht hx⟩ : R) = ⟨t, ht⟩ * ⟨x, hx⟩ from rfl, map_mul, HahnNorm.hahnNorm_mul]

private theorem supNorm_span_range {k L : Type u} [Field k] [Algebra k κ] [CommRing L] [Algebra k L] {R : Subalgebra k L}
    {T : R} (y : HahnArc k κ R T) {X : Type*} (E : X → L) (hE : ∀ x, E x ∈ R) :
    supNorm y (Ideal.span {p : R | (p : L) ∈ Set.range E} : Set R) =
      sSup (Set.range fun x => subNorm R y.toAlgHom.toRingHom (E x)) := by
  have h := norm_span_image_eq_sSup y E hE Set.univ
  simp only [Set.image_univ] at h
  exact h

private theorem sSup_range_subNorm_eq {k KY L : Type u} [Field k] [Field KY] [Algebra k KY] [Field L] [Algebra k L]
    {B : Type u} {ι : Type*} (P : Subalgebra k KY) (R : Subalgebra k L) (Ψ : KY →ₐ[k] L) (hP : ∀ x ∈ P, Ψ x ∈ R)
    (θ : R →+* HahnRing κ) (w : ι → KY) (hw : ∀ i, w i ∈ P) (d : B → KY) (hd : ∀ z, d z ∈ P) (I : Set B)
    (hspan : _root_.Desingularization.LogRegularModels.spanIn P (Set.range w) =
      _root_.Desingularization.LogRegularModels.spanIn P (d '' I)) :
    sSup (Set.range fun i => subNorm R θ (Ψ (w i))) = sSup ((fun z => subNorm R θ (Ψ (d z))) '' I) := by
  rw [← sSup_subNorm_chain P R Ψ hP θ (Set.range w) (by rintro _ ⟨i, rfl⟩; exact hw i) d hd I hspan, ← Set.range_comp]
  rfl

theorem jacobian_norm_chain {k KY L : Type u} [Field k] [Algebra k κ] [Field KY] [Algebra k KY] [Field L] [Algebra k L]
    {B : Type u} {ι : Type*} (P : Subalgebra k KY) (R : Subalgebra k L) (Ψ : KY →ₐ[k] L) (hP : ∀ x ∈ P, Ψ x ∈ R) {T : R}
    (y : HahnArc k κ R T) (v : ι → KY) (hv : ∀ i, v i ∈ P) (d : B → KY) (hd : ∀ z, d z ∈ P) (I : Set B)
    (hspan : _root_.Desingularization.LogRegularModels.spanIn P (Set.range v) = _root_.Desingularization.LogRegularModels.spanIn P (d '' I)) :
    supNorm y (Ideal.span {p : R | (p : L) ∈ Set.range fun i => Ψ (v i)} : Set R) =
      sSup ((fun z => subNorm R y.toAlgHom.toRingHom (Ψ (d z))) '' I) := by
  exact (supNorm_span_range y (fun i => Ψ (v i)) (fun i => hP _ (hv i))).trans
    (sSup_range_subNorm_eq P R Ψ hP _ v hv d hd I hspan)

theorem normal_norm_chain {k KY L : Type u} [Field k] [Algebra k κ] [Field KY] [Algebra k KY] [Field L] [Algebra k L]
    {B : Type u} {ι₁ ι₂ : Type*} (P : Subalgebra k KY) (R : Subalgebra k L) (Ψ : KY →ₐ[k] L) (hP : ∀ x ∈ P, Ψ x ∈ R)
    (u : ι₁ → KY) (v : ι₂ → KY) (hu : ∀ i, u i ∈ P) (hv : ∀ i, v i ∈ P) {t : KY} (ht : t ∈ P) (M' : ℕ)
    (d : B → KY) (hd : ∀ z, d z ∈ P) (In Ij : Set B)
    (hspanN : _root_.Desingularization.LogRegularModels.spanIn P (Set.range u) = _root_.Desingularization.LogRegularModels.spanIn P (d '' In)) (hspanJ : _root_.Desingularization.LogRegularModels.spanIn P (Set.range v) = _root_.Desingularization.LogRegularModels.spanIn P (d '' Ij))
    (y : HahnArc k κ R ⟨Ψ t, hP t ht⟩) :
    supNorm y (Ideal.span {p : R | (p : L) ∈ Set.range fun e => Ψ (Sum.elim u (fun j => t ^ M' * v j) e)} : Set R) =
      max (sSup ((fun z => subNorm R y.toAlgHom.toRingHom (Ψ (d z))) '' In))
        (hahnNorm (y.toAlgHom ⟨Ψ t, hP t ht⟩) ^ M' * sSup ((fun z => subNorm R y.toAlgHom.toRingHom (Ψ (d z))) '' Ij)) := by
  have hmem : ∀ e, Ψ (Sum.elim u (fun j => t ^ M' * v j) e) ∈ R := by
    rintro (i | j)
    · exact hP _ (hu i)
    · exact hP _ (mul_mem (pow_mem ht M') (hv j))
  refine (supNorm_span_range y _ hmem).trans ?_
  rw [← Set.image_univ, ← Set.range_inl_union_range_inr,
    sSup_image_union_eq_max _ (fun _ => subNorm_nonneg _ _) (fun _ => subNorm_le_one _ _),
    ← Set.range_comp, ← Set.range_comp]
  congr 1
  · exact sSup_range_subNorm_eq P R Ψ hP _ u hu d hd In hspanN
  · have hfun : ((fun e => subNorm R y.toAlgHom.toRingHom (Ψ (Sum.elim u (fun j => t ^ M' * v j) e))) ∘ Sum.inr) =
        fun j => hahnNorm (y.toAlgHom ⟨Ψ t, hP t ht⟩) ^ M' * subNorm R y.toAlgHom.toRingHom (Ψ (v j)) := by
      funext j
      simp only [Function.comp_apply, Sum.elim_inr, map_mul, map_pow]
      rw [subNorm_mul y.toAlgHom (pow_mem (hP t ht) M') (hP _ (hv j)), norm_pow_subalgebra y.toAlgHom (hP t ht) M']
    rw [hfun, ← Set.image_univ, sSup_image_const_mul _ (pow_nonneg (HahnNorm.hahnNorm_nonneg _) _), Set.image_univ,
      sSup_range_subNorm_eq P R Ψ hP _ v hv d hd Ij hspanJ]

theorem norm_span_union_mul {k L : Type u} [Field k] [Algebra k κ] [CommRing L] [Algebra k L] {R : Subalgebra k L} {T : R}
    (y : HahnArc k κ R T) {X : Type*} (E : X → L) (hE : ∀ x, E x ∈ R) (J₁ J₂ : Set X) {t : L} (ht : t ∈ R) :
    supNorm y (Ideal.span {p : R | (p : L) ∈ E '' J₁ ∪ (fun z => t * z) '' (E '' J₂)} : Set R) =
      max (sSup ((fun x => subNorm R y.toAlgHom.toRingHom (E x)) '' J₁))
        (hahnNorm (y.toAlgHom ⟨t, ht⟩) * sSup ((fun x => subNorm R y.toAlgHom.toRingHom (E x)) '' J₂)) := by
  have hS : E '' J₁ ∪ (fun z => t * z) '' (E '' J₂) ⊆ (R : Set L) := by
    rintro _ (⟨x, -, rfl⟩ | ⟨_, ⟨x, -, rfl⟩, rfl⟩)
    · exact hE x
    · exact mul_mem ht (hE x)
  rw [norm_span_eq_sSup_subNorm y _ hS,
    sSup_image_union_eq_max _ (subNorm_nonneg _) (subNorm_le_one _)]
  simp only [Set.image_image]
  congr 1
  rw [← sSup_image_const_mul _ (HahnNorm.hahnNorm_nonneg _)]
  congr 1
  exact Set.image_congr (fun x _ => subNorm_mul y.toAlgHom ht (hE x))

theorem norm_span_insert {k L : Type u} [Field k] [Algebra k κ] [CommRing L] [Algebra k L] {R : Subalgebra k L} {T : R}
    (y : HahnArc k κ R T) {X : Type*} (E : X → L) (hE : ∀ x, E x ∈ R) (J : Set X) {t : L} (ht : t ∈ R) :
    supNorm y (Ideal.span {p : R | (p : L) ∈ insert t (E '' J)} : Set R) =
      max (hahnNorm (y.toAlgHom ⟨t, ht⟩)) (sSup ((fun x => subNorm R y.toAlgHom.toRingHom (E x)) '' J)) := by
  have hS : insert t (E '' J) ⊆ (R : Set L) := by
    rintro _ (rfl | ⟨x, -, rfl⟩)
    · exact ht
    · exact hE x
  rw [norm_span_eq_sSup_subNorm y _ hS, Set.insert_eq,
    sSup_image_union_eq_max _ (subNorm_nonneg _) (subNorm_le_one _), Set.image_singleton, csSup_singleton,
    subNorm_algHom_apply y.toAlgHom ht, Set.image_image]

theorem norm_span_singleton {k L : Type u} [Field k] [Algebra k κ] [CommRing L] [Algebra k L] {R : Subalgebra k L} {T : R}
    (y : HahnArc k κ R T) {t : L} (ht : t ∈ R) : supNorm y (Ideal.span {(⟨t, ht⟩ : R)} : Set R) = hahnNorm (y.toAlgHom ⟨t, ht⟩) := by
  have hset : ({(⟨t, ht⟩ : R)} : Set R) = {p : R | (p : L) ∈ ({t} : Set L)} := by
    ext p
    simp [Subtype.ext_iff]
  rw [hset, norm_span_eq_sSup_subNorm y _ (Set.singleton_subset_iff.mpr ht), Set.image_singleton, csSup_singleton,
    subNorm_algHom_apply y.toAlgHom ht]

end SubalgebraArcNorms

end

end Desingularization.FunctorialResolution.JetTubes
