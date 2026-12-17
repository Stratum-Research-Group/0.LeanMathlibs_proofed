import Desingularization.FunctorialResolution.JetTubes.PointNorms.ChartPointsOfTubes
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
open scoped Pointwise

noncomputable section

namespace SubalgebraArcNorms

variable {κ : Type u} [Field κ]

theorem sSup_image_union_eq_max {X : Type*} (F : X → ℝ) (h0 : ∀ x, 0 ≤ F x) (h1 : ∀ x, F x ≤ 1) (A B : Set X) :
    sSup (F '' (A ∪ B)) = max (sSup (F '' A)) (sSup (F '' B)) := by
  have hb : ∀ S : Set X, BddAbove (F '' S) := fun S => ⟨1, by rintro _ ⟨x, -, rfl⟩; exact h1 x⟩
  have hn : ∀ S : Set X, 0 ≤ sSup (F '' S) := fun S => Real.sSup_nonneg (by rintro _ ⟨x, -, rfl⟩; exact h0 x)
  rw [Set.image_union]
  rcases (F '' A).eq_empty_or_nonempty with hA | hA
  · rw [hA, Set.empty_union, Real.sSup_empty, max_eq_right (hn B)]
  rcases (F '' B).eq_empty_or_nonempty with hB | hB
  · rw [hB, Set.union_empty, Real.sSup_empty, max_eq_left (hn A)]
  exact csSup_union (hb A) hA (hb B) hB

theorem sSup_image_const_mul {X : Type*} (F : X → ℝ) {c : ℝ} (hc : 0 ≤ c) (J : Set X) :
    sSup ((fun x => c * F x) '' J) = c * sSup (F '' J) := by
  have h : (fun x => c * F x) '' J = c • (F '' J) := by
    rw [← Set.image_smul, Set.image_image]
    rfl
  rw [h, Real.sSup_smul_of_nonneg hc, smul_eq_mul]

open Classical in
def subNorm {k L : Type u} [Field k] [CommRing L] [Algebra k L] (R : Subalgebra k L) (θ : R →+* HahnRing κ) (x : L) : ℝ :=
  if h : x ∈ R then hahnNorm (θ ⟨x, h⟩) else 0

theorem subNorm_of_mem {k L : Type u} [Field k] [CommRing L] [Algebra k L] {R : Subalgebra k L} (θ : R →+* HahnRing κ) {x : L}
    (h : x ∈ R) : subNorm R θ x = hahnNorm (θ ⟨x, h⟩) := by
  unfold subNorm
  rw [dif_pos h]

theorem subNorm_nonneg {k L : Type u} [Field k] [CommRing L] [Algebra k L] {R : Subalgebra k L} (θ : R →+* HahnRing κ) (x : L) :
    0 ≤ subNorm R θ x := by
  unfold subNorm
  split_ifs
  · exact HahnNorm.hahnNorm_nonneg _
  · exact le_rfl

theorem subNorm_le_one {k L : Type u} [Field k] [CommRing L] [Algebra k L] {R : Subalgebra k L} (θ : R →+* HahnRing κ) (x : L) :
    subNorm R θ x ≤ 1 := by
  unfold subNorm
  split_ifs
  · exact HahnNorm.hahnNorm_le_one _
  · exact zero_le_one

theorem subNorm_algHom_apply {k L : Type u} [Field k] [Algebra k κ] [CommRing L] [Algebra k L] {R : Subalgebra k L}
    (θ : R →ₐ[k] HahnRing κ) {x : L} (h : x ∈ R) : subNorm R θ.toRingHom x = hahnNorm (θ ⟨x, h⟩) := by
  rw [subNorm_of_mem _ h]
  rfl

theorem isUnit_map_mul_pair {P E C : Type u} [CommRing P] [CommRing E] [Algebra P E] [CommRing C] (f : E →+* C) (a b : P)
    (h : IsUnit (algebraMap P E (a * b))) : IsUnit (f (algebraMap P E a) * f (algebraMap P E b)) := by
  rw [← map_mul f, ← map_mul (algebraMap P E)]
  exact h.map f

private lemma subNorm_add_le_max {k L : Type u} [Field k] [CommRing L] [Algebra k L] {R : Subalgebra k L}
    (θ : R →+* HahnRing κ) {x y : L} (hx : x ∈ R) (hy : y ∈ R) :
    subNorm R θ (x + y) ≤ max (subNorm R θ x) (subNorm R θ y) := by
  rw [subNorm_of_mem θ hx, subNorm_of_mem θ hy, subNorm_of_mem θ (add_mem hx hy)]
  have h : (⟨x + y, add_mem hx hy⟩ : R) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
  rw [h, map_add]
  exact HahnNorm.hahnNorm_add_le_max _ _

private lemma subNorm_mul_of_mem {k L : Type u} [Field k] [CommRing L] [Algebra k L] {R : Subalgebra k L}
    (θ : R →+* HahnRing κ) {x y : L} (hx : x ∈ R) (hy : y ∈ R) :
    subNorm R θ (x * y) = subNorm R θ x * subNorm R θ y := by
  rw [subNorm_of_mem θ hx, subNorm_of_mem θ hy, subNorm_of_mem θ (mul_mem hx hy)]
  have h : (⟨x * y, mul_mem hx hy⟩ : R) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
  rw [h, map_mul]
  exact HahnNorm.hahnNorm_mul _ _

theorem sSup_subNorm_span_map {k KY L : Type u} [Field k] [CommRing KY] [Algebra k KY] [CommRing L] [Algebra k L]
    (P : Subalgebra k KY) (R : Subalgebra k L) (Ψ : KY →ₐ[k] L) (hP : ∀ x ∈ P, Ψ x ∈ R) (θ : R →+* HahnRing κ)
    (G : Set KY) (hG : G ⊆ P) :
    sSup ((fun x => subNorm R θ (Ψ x)) '' (Submodule.span P G : Set KY)) = sSup ((fun x => subNorm R θ (Ψ x)) '' G) := by
  have hb : ∀ S : Set KY, BddAbove ((fun x => subNorm R θ (Ψ x)) '' S) :=
    fun S => ⟨1, by rintro _ ⟨x, -, rfl⟩; exact subNorm_le_one θ _⟩
  have hM : 0 ≤ sSup ((fun x => subNorm R θ (Ψ x)) '' G) :=
    Real.sSup_nonneg (by rintro _ ⟨x, -, rfl⟩; exact subNorm_nonneg θ _)
  have key : ∀ x (hx : x ∈ Submodule.span P G),
      x ∈ P ∧ subNorm R θ (Ψ x) ≤ sSup ((fun x => subNorm R θ (Ψ x)) '' G) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem g hg => exact ⟨hG hg, le_csSup (hb G) ⟨g, hg, rfl⟩⟩
    | zero =>
      refine ⟨zero_mem P, ?_⟩
      have h0 : subNorm R θ (Ψ 0) = 0 := by
        rw [map_zero, subNorm_of_mem θ (zero_mem R)]
        exact (congrArg hahnNorm (map_zero θ)).trans HahnNorm.hahnNorm_zero
      rw [h0]
      exact hM
    | add x y _ _ ihx ihy =>
      refine ⟨add_mem ihx.1 ihy.1, ?_⟩
      rw [map_add]
      exact (subNorm_add_le_max θ (hP x ihx.1) (hP y ihy.1)).trans (max_le ihx.2 ihy.2)
    | smul a x _ ih =>
      have hax : a • x = (a : KY) * x := by rw [Subalgebra.smul_def, smul_eq_mul]
      refine ⟨by rw [hax]; exact mul_mem a.2 ih.1, ?_⟩
      rw [hax, map_mul, subNorm_mul_of_mem θ (hP _ a.2) (hP x ih.1)]
      calc _ ≤ 1 * subNorm R θ (Ψ x) :=
            mul_le_mul_of_nonneg_right (subNorm_le_one θ _) (subNorm_nonneg θ _)
        _ ≤ _ := by rw [one_mul]; exact ih.2
  apply le_antisymm
  · exact Real.sSup_le (by rintro _ ⟨x, hx, rfl⟩; exact (key x hx).2) hM
  · rcases G.eq_empty_or_nonempty with hG0 | hG0
    · rw [hG0, Set.image_empty, Real.sSup_empty]
      exact Real.sSup_nonneg (by rintro _ ⟨x, -, rfl⟩; exact subNorm_nonneg θ _)
    · exact csSup_le_csSup (hb _) (hG0.image _) (Set.image_mono Submodule.subset_span)

theorem sSup_subNorm_chain {k KY L : Type u} [Field k] [Field KY] [Algebra k KY] [Field L] [Algebra k L] {B : Type u}
    (P : Subalgebra k KY) (R : Subalgebra k L) (Ψ : KY →ₐ[k] L) (hP : ∀ x ∈ P, Ψ x ∈ R) (θ : R →+* HahnRing κ)
    (G : Set KY) (hG : G ⊆ P) (d : B → KY) (hd : ∀ z, d z ∈ P) (I : Set B)
    (hspan : _root_.Desingularization.LogRegularModels.spanIn P G = _root_.Desingularization.LogRegularModels.spanIn P (d '' I)) :
    sSup ((fun x => subNorm R θ (Ψ x)) '' G) = sSup ((fun z => subNorm R θ (Ψ (d z))) '' I) := by
  have hdI : d '' I ⊆ P := by
    rintro _ ⟨z, -, rfl⟩
    exact hd z
  have hs : (Submodule.span P G : Set KY) = (Submodule.span P (d '' I) : Set KY) := hspan
  rw [← sSup_subNorm_span_map P R Ψ hP θ G hG, hs, sSup_subNorm_span_map P R Ψ hP θ (d '' I) hdI,
    Set.image_image]

theorem norm_span_eq_sSup_subNorm {k L : Type u} [Field k] [Algebra k κ] [CommRing L] [Algebra k L] {R : Subalgebra k L} {T : R}
    (y : HahnArc k κ R T) (E : Set L) (hE : E ⊆ R) :
    supNorm y (Ideal.span {p : R | (p : L) ∈ E} : Set R) = sSup (subNorm R y.toAlgHom.toRingHom '' E) := by
  change ArcNorms.setSupNorm y.toAlgHom _ = _
  rw [ArcNorms.setSupNorm_span]
  unfold ArcNorms.setSupNorm
  congr 1
  ext r
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, hp, by rw [subNorm_of_mem _ p.2]; rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hE hx⟩, hx, by rw [subNorm_of_mem _ (hE hx)]; rfl⟩

theorem norm_span_image_eq_sSup {k L : Type u} [Field k] [Algebra k κ] [CommRing L] [Algebra k L] {R : Subalgebra k L} {T : R}
    (y : HahnArc k κ R T) {X : Type*} (E : X → L) (hE : ∀ x, E x ∈ R) (J : Set X) :
    supNorm y (Ideal.span {p : R | (p : L) ∈ E '' J} : Set R) = sSup ((fun x => subNorm R y.toAlgHom.toRingHom (E x)) '' J) := by
  have hE' : E '' J ⊆ R := by
    rintro _ ⟨x, -, rfl⟩
    exact hE x
  rw [norm_span_eq_sSup_subNorm y (E '' J) hE', Set.image_image]

def pullbackArc {k E R' : Type u} [Field k] [Algebra k κ] [CommRing E] [Algebra k E] [CommRing R'] [Algebra k R']
    (e : E →ₐ[k] R') {T : E} {T' : R'} (h : e T = T') (y : HahnArc k κ R' T') : HahnArc k κ E T where
  toAlgHom := y.toAlgHom.comp e
  parameter_ne_zero := by rw [AlgHom.comp_apply, h]; exact y.parameter_ne_zero
  hahnNorm_parameter_lt_one := by rw [AlgHom.comp_apply, h]; exact y.hahnNorm_parameter_lt_one

theorem pullbackArc_apply {k E R' : Type u} [Field k] [Algebra k κ] [CommRing E] [Algebra k E] [CommRing R'] [Algebra k R']
    (e : E →ₐ[k] R') {T : E} {T' : R'} (h : e T = T') (y : HahnArc k κ R' T') (x : E) : (pullbackArc e h y).toAlgHom x = y.toAlgHom (e x) :=
  rfl

def restrictArc {k KY L : Type u} [Field k] [Algebra k κ] [CommRing KY] [Algebra k KY] [CommRing L] [Algebra k L]
    (P : Subalgebra k KY) (R : Subalgebra k L) (Ψ : KY →ₐ[k] L) (hP : ∀ x ∈ P, Ψ x ∈ R) (θ : R →ₐ[k] HahnRing κ) :
    P →ₐ[k] HahnRing κ :=
  θ.comp ((Ψ.comp P.val).codRestrict R (fun x => hP _ x.2))

theorem restrictArc_apply {k KY L : Type u} [Field k] [Algebra k κ] [CommRing KY] [Algebra k KY] [CommRing L] [Algebra k L]
    (P : Subalgebra k KY) (R : Subalgebra k L) (Ψ : KY →ₐ[k] L) (hP : ∀ x ∈ P, Ψ x ∈ R) (θ : R →ₐ[k] HahnRing κ)
    {x : KY} (hx : x ∈ P) : restrictArc P R Ψ hP θ ⟨x, hx⟩ = θ ⟨Ψ x, hP x hx⟩ := rfl

theorem norm_restrictArc {k KY L : Type u} [Field k] [Algebra k κ] [CommRing KY] [Algebra k KY] [CommRing L] [Algebra k L]
    (P : Subalgebra k KY) (R : Subalgebra k L) (Ψ : KY →ₐ[k] L) (hP : ∀ x ∈ P, Ψ x ∈ R) (θ : R →ₐ[k] HahnRing κ)
    {x : KY} (hx : x ∈ P) : hahnNorm (restrictArc P R Ψ hP θ ⟨x, hx⟩) = subNorm R θ.toRingHom (Ψ x) := by
  rw [restrictArc_apply, subNorm_of_mem _ (hP x hx)]
  rfl

theorem restrictArc_parameter_ne_zero {k KY L : Type u} [Field k] [Algebra k κ] [CommRing KY] [Algebra k KY] [CommRing L] [Algebra k L]
    (P : Subalgebra k KY) (R : Subalgebra k L) (Ψ : KY →ₐ[k] L) (hP : ∀ x ∈ P, Ψ x ∈ R) {T : KY} (hTP : T ∈ P)
    (hT : Ψ T ∈ R) (y : HahnArc k κ R ⟨Ψ T, hT⟩) : restrictArc P R Ψ hP y.toAlgHom ⟨T, hTP⟩ ≠ 0 := by
  rw [restrictArc_apply]
  exact y.parameter_ne_zero

theorem norm_restrictArc_parameter_lt_one {k KY L : Type u} [Field k] [Algebra k κ] [CommRing KY] [Algebra k KY] [CommRing L] [Algebra k L]
    (P : Subalgebra k KY) (R : Subalgebra k L) (Ψ : KY →ₐ[k] L) (hP : ∀ x ∈ P, Ψ x ∈ R) {T : KY} (hTP : T ∈ P)
    (hT : Ψ T ∈ R) (y : HahnArc k κ R ⟨Ψ T, hT⟩) : hahnNorm (restrictArc P R Ψ hP y.toAlgHom ⟨T, hTP⟩) < 1 := by
  rw [restrictArc_apply]
  exact y.hahnNorm_parameter_lt_one

theorem comp_away_lift {k P B C : Type u} [Field k] [CommRing P] [Algebra k P] [CommRing B] [Algebra k B] [CommRing C]
    [Algebra k C] {s : P} {Ls : Type u} [CommRing Ls] [Algebra P Ls] [IsLocalization.Away s Ls]
    (χ : P →ₐ[k] B) (hχ : IsUnit (χ s)) (f : B →ₐ[k] C) (hf : IsUnit ((f.comp χ) s)) (x : Ls) :
    f (IsLocalization.Away.lift (S := Ls) s hχ x) = IsLocalization.Away.lift (S := Ls) s hf x := by
  have h : ((f : B →+* C).comp (IsLocalization.Away.lift (S := Ls) s hχ)) =
      IsLocalization.Away.lift (S := Ls) s hf := by
    apply IsLocalization.ringHom_ext (Submonoid.powers s)
    ext p
    simp [IsLocalization.Away.lift, IsLocalization.lift_eq]
  exact RingHom.congr_fun h x

theorem isUnit_of_inv_mem {k F : Type u} [Field k] [Field F] [Algebra k F] {R : Subalgebra k F} (x : R) (hx : (x : F) ≠ 0)
    (hinv : (x : F)⁻¹ ∈ R) : IsUnit x := by
  refine isUnit_iff_exists_inv.mpr ⟨⟨_, hinv⟩, Subtype.ext ?_⟩
  show (x : F) * (x : F)⁻¹ = 1
  exact mul_inv_cancel₀ hx

end SubalgebraArcNorms

end

end Desingularization.FunctorialResolution.JetTubes
