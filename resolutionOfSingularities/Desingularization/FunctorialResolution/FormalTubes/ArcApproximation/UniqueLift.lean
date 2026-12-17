import Desingularization.FunctorialResolution.FormalTubes.NewtonConditions
import Desingularization.FunctorialResolution.FormalTubes.FittingConditions
import Desingularization.FunctorialResolution.FormalTubes.HahnNorm.Basic
import Desingularization.FunctorialResolution.FormalTubes.TaylorLifts
import Desingularization.FunctorialResolution.FormalTubes.MatrixNewton.UniqueSolution
import Desingularization.FunctorialResolution.FormalTubes.Rigidity.NormBalls
open Polynomial

universe u

namespace Desingularization.FunctorialResolution.FormalTubes
namespace ArcApproximation

open HahnNorm

section

variable {κ : Type u} [Field κ]

lemma norm_pow (x : HahnRing κ) (n : ℕ) : hahnNorm (x ^ n) = hahnNorm x ^ n := by
  induction n with
  | zero => simp [hahnNorm_one]
  | succ n ih => rw [pow_succ, hahnNorm_mul, ih, pow_succ]

lemma norm_pos {x : HahnRing κ} (hx : x ≠ 0) : 0 < hahnNorm x :=
  lt_of_le_of_ne (hahnNorm_nonneg x) (fun h => hx (hahnNorm_eq_zero_iff.1 h.symm))

lemma mem_span_pow_iff_norm_le {t : HahnRing κ} (ht : t ≠ 0) (m : ℕ) (x : HahnRing κ) :
    x ∈ Ideal.span {t ^ m} ↔ hahnNorm x ≤ hahnNorm t ^ m := by
  rw [Ideal.mem_span_singleton, dvd_iff_hahnNorm_le (pow_ne_zero m ht), _root_.Desingularization.FunctorialResolution.FormalTubes.ArcApproximation.norm_pow]

lemma residue_eq_of_sub_mem_span {t : HahnRing κ} (ht1 : hahnNorm t < 1) {x y : HahnRing κ} (h : x - y ∈ Ideal.span {t}) : residue x = residue y := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 h
  have hx : x = y + t * c := by rw [← hc]; ring
  rw [hx, residue_add, residue_mul, residue_eq_zero_iff.2 ht1, zero_mul, add_zero]

end

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {B : Type u} [CommRing B] [Algebra k B] {F : GenericallySmoothFamily k B} {A : Type u} [CommRing A] [Algebra k A]

lemma exists_preimage_mod_pow (E : EtaleCoordinateChart F A) (n : ℕ) (b : B) : ∃ a : A, b - E.restriction a ∈ Ideal.span {F.parameter ^ n} := by
  induction n generalizing b with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih b
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 ha
    obtain ⟨a', ha'⟩ := E.surjective_mod_parameter c
    obtain ⟨x, hx⟩ := Ideal.mem_span_singleton.1 ha'
    refine ⟨a + E.parameter ^ n * a', Ideal.mem_span_singleton.2 ⟨x, ?_⟩⟩
    rw [map_add, map_mul, map_pow, E.restriction_parameter]
    linear_combination hc + F.parameter ^ n * hx

lemma mem_preimageIdeal_iff {E : EtaleCoordinateChart F A} {N : ℕ} {a : A} : a ∈ E.vanishingIdeal N ↔ E.restriction a ∈ Ideal.span {F.parameter ^ N} := Iff.rfl

lemma exists_sub_pow_mul_mem_preimageIdeal (E : EtaleCoordinateChart F A) {n N : ℕ} (hnN : n ≤ N) {a : A} (ha : a ∈ E.vanishingIdeal n) :
    ∃ a' : A, a - E.parameter ^ n * a' ∈ E.vanishingIdeal N := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (mem_preimageIdeal_iff.1 ha)
  obtain ⟨a', ha'⟩ := exists_preimage_mod_pow E (N - n) c
  obtain ⟨x, hx⟩ := Ideal.mem_span_singleton.1 ha'
  refine ⟨a', mem_preimageIdeal_iff.2 (Ideal.mem_span_singleton.2 ⟨x, ?_⟩)⟩
  have e : F.parameter ^ N = F.parameter ^ n * F.parameter ^ (N - n) := by rw [← pow_add, Nat.add_sub_cancel' hnN]
  rw [map_sub, map_mul, map_pow, E.restriction_parameter, hc, e]
  linear_combination F.parameter ^ n * hx

lemma norm_apply_le_sup {T : A} (y : HahnArc k κ A T) {S : Set A} {a : A} (ha : a ∈ S) : hahnNorm (y.toAlgHom a) ≤ _root_.Desingularization.FunctorialResolution.FormalTubes.supNorm y S :=
  le_csSup ⟨1, by rintro _ ⟨b, _, rfl⟩; exact hahnNorm_le_one _⟩ ⟨a, ha, rfl⟩

lemma HahnArc.ext_of_algHom_eq {T : B} {P₁ P₂ : HahnArc k κ B T} (h : P₁.toAlgHom = P₂.toAlgHom) : P₁ = P₂ := by
  cases P₁; cases P₂; cases h; rfl

lemma algHom_eq_of_comp_eq (E : EtaleCoordinateChart F A) (ψ₁ ψ₂ : B →ₐ[k] HahnRing κ) (h : ψ₁.comp E.restriction = ψ₂.comp E.restriction)
    (ht : ψ₁ F.parameter ≠ 0) (ht1 : hahnNorm (ψ₁ F.parameter) < 1) : ψ₁ = ψ₂ := by
  have hT : ψ₂ F.parameter = ψ₁ F.parameter := by
    have := DFunLike.congr_fun h E.parameter
    simp only [AlgHom.comp_apply, E.restriction_parameter] at this
    exact this.symm
  refine AlgHom.ext fun b => ?_
  rw [← sub_eq_zero]
  refine MatrixNewton.eq_zero_of_forall_pow_dvd (isHausdorff_of_hahnNorm_lt_one ht ht1) _ fun n => ?_
  obtain ⟨a, ha⟩ := exists_preimage_mod_pow E n b
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 ha
  have hb : b = E.restriction a + F.parameter ^ n * c := by rw [← hc]; ring
  have ha' : ψ₁ (E.restriction a) = ψ₂ (E.restriction a) := DFunLike.congr_fun h a
  refine ⟨ψ₁ c - ψ₂ c, ?_⟩
  rw [hb, map_add, map_add, map_mul, map_mul, map_pow, map_pow, ha', hT]
  ring

lemma sameResidue_of_sub_mem_span {t : HahnRing κ} (ht1 : hahnNorm t < 1) (g₁ g₂ : A →ₐ[k] HahnRing κ) (h : ∀ a, g₁ a - g₂ a ∈ Ideal.span {t}) :
    SameResidues g₁ g₂ := fun a => residue_eq_of_sub_mem_span ht1 (h a)

lemma dist_le {R : ℕ} (y : Fin R → A) (P Q : A →ₐ[k] HahnRing κ) (hs : SameResidues P Q) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i, hahnNorm (P (y i) - Q (y i)) ≤ r) : arcDist y P Q ≤ r := by
  unfold arcDist; rw [if_pos hs]; exact Real.iSup_le h hr

lemma norm_sub_le_dist {R : ℕ} (y : Fin R → A) (P Q : A →ₐ[k] HahnRing κ) (hs : SameResidues P Q) (i : Fin R) :
    hahnNorm (P (y i) - Q (y i)) ≤ arcDist y P Q := by
  unfold arcDist; rw [if_pos hs]
  exact le_ciSup (f := fun i => hahnNorm (P (y i) - Q (y i))) (Set.finite_range _).bddAbove i

lemma sameResidue_of_dist_lt_one {R : ℕ} (y : Fin R → A) (P Q : A →ₐ[k] HahnRing κ) (h : arcDist y P Q < 1) : SameResidues P Q := by
  by_contra hs
  unfold arcDist at h; rw [if_neg hs] at h; exact lt_irrefl _ h

lemma sum_eq_sum_embedding {M : Type*} [AddCommMonoid M] {c R : ℕ} (J : Fin c ↪ Fin R) (w : Fin R → M)
    (h : ∀ l, l ∉ Set.range J → w l = 0) : ∑ l, w l = ∑ j, w (J j) := by
  rw [← Finset.sum_map Finset.univ J w]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun l _ hl => h l ?_
  rintro ⟨j, rfl⟩
  exact hl (Finset.mem_map_of_mem J (Finset.mem_univ j))

lemma exists_jacobian_minor_norm_ge (hFJ : FittingIdealEqJacobian.{u}) (E : EtaleCoordinateChart F A) (y : HahnArc k κ A E.parameter) {n N : ℕ} (hhn : F.fittingExponent < n)
    (hI : _root_.Desingularization.FunctorialResolution.FormalTubes.supNorm y (E.vanishingIdeal N) ≤ hahnNorm (y.toAlgHom E.parameter) ^ n) :
    ∃ (g : Fin E.codim → A) (J : Fin E.codim ↪ Fin E.numCoords), (∀ i, g i ∈ E.vanishingIdeal N) ∧
      hahnNorm (y.toAlgHom E.parameter) ^ F.fittingExponent ≤ hahnNorm (y.toAlgHom (E.jacobianDet g J)) := by
  set t := y.toAlgHom E.parameter with ht
  have ht0 : t ≠ 0 := y.parameter_ne_zero
  have ht1 : hahnNorm t < 1 := y.hahnNorm_parameter_lt_one
  have hmem : F.parameter ^ F.fittingExponent ∈ (Ideal.span (E.jacobianDets N)).map E.restriction ⊔ Ideal.span {F.parameter ^ N} := by
    rw [← hFJ k B A F E N]; exact Ideal.mem_sup_left F.parameter_pow_mem_fittingIdeal
  have lift : ∀ x ∈ (Ideal.span (E.jacobianDets N)).map E.restriction ⊔ Ideal.span {F.parameter ^ N},
      ∃ a ∈ Ideal.span (E.jacobianDets N), x - E.restriction a ∈ Ideal.span {F.parameter ^ N} := by
    intro x hx
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.1 hx
    rw [Ideal.map_span] at hu
    clear hx
    have key : ∃ a ∈ Ideal.span (E.jacobianDets N), u - E.restriction a ∈ Ideal.span {F.parameter ^ N} := by
      induction hu using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨s, hs, rfl⟩ := hx
        exact ⟨s, Ideal.subset_span hs, by simp⟩
      | zero => exact ⟨0, Ideal.zero_mem _, by simp⟩
      | add x z _ _ hx hz =>
        obtain ⟨a₁, h₁, e₁⟩ := hx
        obtain ⟨a₂, h₂, e₂⟩ := hz
        refine ⟨a₁ + a₂, Ideal.add_mem _ h₁ h₂, ?_⟩
        rw [map_add]
        convert Ideal.add_mem _ e₁ e₂ using 1
        ring
      | smul b x _ hx =>
        obtain ⟨a, ha, e⟩ := hx
        obtain ⟨ab, hab⟩ := exists_preimage_mod_pow E N b
        refine ⟨ab * a, Ideal.mul_mem_left _ _ ha, ?_⟩
        rw [smul_eq_mul, map_mul]
        have e' : b * x - E.restriction ab * E.restriction a = (b - E.restriction ab) * x + E.restriction ab * (x - E.restriction a) := by ring
        rw [e']
        exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hab) (Ideal.mul_mem_left _ _ e)
    obtain ⟨a, ha, e⟩ := key
    exact ⟨a, ha, by convert Ideal.add_mem _ e hw using 1; ring⟩
  obtain ⟨a, ha, e⟩ := lift _ hmem
  have hi : E.parameter ^ F.fittingExponent - a ∈ E.vanishingIdeal N := mem_preimageIdeal_iff.2 (by rwa [map_sub, map_pow, E.restriction_parameter])
  by_contra hcon
  push Not at hcon
  have hsmall : ∀ x ∈ Ideal.span (E.jacobianDets N), hahnNorm (y.toAlgHom x) < hahnNorm t ^ F.fittingExponent := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, hg, J, rfl⟩ := hx
      exact hcon g J hg
    | zero => rw [map_zero, hahnNorm_zero]; exact pow_pos (norm_pos ht0) _
    | add x z _ _ hx hz => rw [map_add]; exact lt_of_le_of_lt (hahnNorm_add_le_max _ _) (max_lt hx hz)
    | smul b x _ hx =>
      rw [smul_eq_mul, map_mul, hahnNorm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (hahnNorm_nonneg _) (hahnNorm_le_one _)) hx
  have h1 : hahnNorm (y.toAlgHom (E.parameter ^ F.fittingExponent - a)) < hahnNorm t ^ F.fittingExponent :=
    calc hahnNorm (y.toAlgHom (E.parameter ^ F.fittingExponent - a)) ≤ _root_.Desingularization.FunctorialResolution.FormalTubes.supNorm y (E.vanishingIdeal N) := norm_apply_le_sup y (SetLike.mem_coe.2 hi)
      _ ≤ hahnNorm t ^ n := hI
      _ < hahnNorm t ^ F.fittingExponent := pow_lt_pow_right_of_lt_one₀ (norm_pos ht0) ht1 hhn
  have h2 := hahnNorm_add_le_max (y.toAlgHom a) (y.toAlgHom (E.parameter ^ F.fittingExponent - a))
  rw [← map_add, add_sub_cancel, map_pow, _root_.Desingularization.FunctorialResolution.FormalTubes.ArcApproximation.norm_pow] at h2
  exact lt_irrefl _ (lt_of_le_of_lt h2 (max_lt (hsmall a ha) h1))

lemma sub_mem_span_and_taylor_of_coordinates (E : EtaleCoordinateChart F A) (y : A →ₐ[k] HahnRing κ) (ψ : B →ₐ[k] HahnRing κ) (ht0 : y E.parameter ≠ 0) (ht1 : hahnNorm (y E.parameter) < 1)
    (hψT : ψ F.parameter = y E.parameter) (hs : SameResidues y (ψ.comp E.restriction))
    (hz : ∀ l, (ψ.comp E.restriction) (E.coord l) - y (E.coord l) ∈ Ideal.span {y E.parameter}) :
    (∀ a, (ψ.comp E.restriction) a - y a ∈ Ideal.span {y E.parameter}) ∧ ∀ (a : A) (m : ℕ),
      (ψ.comp E.restriction) a - y a - ∑ l, ((ψ.comp E.restriction) (E.coord l) - y (E.coord l)) * y (E.derivation l a) ∈
        Ideal.span (Set.range fun l => (ψ.comp E.restriction) (E.coord l) - y (E.coord l)) ^ 2 ⊔ Ideal.span {y E.parameter ^ m} := by
  obtain ⟨y', ⟨hy'T, hy'y, hy'a⟩, -⟩ := exists_unique_taylor_lift k A E.parameter E.numCoords E.coord E.derivation E.etale_coordinates E.derivation_parameter E.derivation_coord (HahnRing κ) y
    (fun l => (ψ.comp E.restriction) (E.coord l) - y (E.coord l)) (isAdicCompleteNonZeroDivisor_of_hahnNorm_lt_one ht0 ht1) hz
  have he : y' = ψ.comp E.restriction := Rigidity.eq_of_sameResidues E y' _
    (by rw [hy'T, AlgHom.comp_apply, E.restriction_parameter, hψT])
    (fun l => by rw [hy'y]; ring)
    (fun a => (residue_eq_of_sub_mem_span ht1 (hy'a a).1).trans (hs a))
  subst he
  exact ⟨fun a => (hy'a a).1, fun a m => (hy'a a).2 m⟩

lemma correction_mem_span_of_taylor (E : EtaleCoordinateChart F A) (y ψφ : A →ₐ[k] HahnRing κ) {N μ h : ℕ} (g : Fin E.codim → A) (J : Fin E.codim ↪ Fin E.numCoords)
    (ζ e₀ : Fin E.codim → HahnRing κ) (ht0 : y E.parameter ≠ 0) (hhμ : h ≤ μ) (hμN : 2 * μ ≤ N)
    (hgN : ∀ i, ψφ (g i) ∈ Ideal.span {y E.parameter ^ N})
    (hzJ : ∀ j, ψφ (E.coord (J j)) - y (E.coord (J j)) = y E.parameter ^ μ * ζ j)
    (hzoff : ∀ l, l ∉ Set.range J → ψφ (E.coord l) - y (E.coord l) = 0)
    (htay : ∀ (a : A) (m : ℕ), ψφ a - y a - ∑ l, (ψφ (E.coord l) - y (E.coord l)) * y (E.derivation l a) ∈
        Ideal.span (Set.range fun l => ψφ (E.coord l) - y (E.coord l)) ^ 2 ⊔ Ideal.span {y E.parameter ^ m})
    (hδ : hahnNorm (y E.parameter) ^ h ≤ hahnNorm (y (E.jacobianDet g J)))
    (hnv : ∀ i, y (E.newtonVector g J i) = y (E.jacobianDet g J) * y E.parameter ^ μ * e₀ i) :
    ∀ i, ζ i + e₀ i ∈ Ideal.span {y E.parameter ^ (μ - h)} := by
  set t := y E.parameter with ht
  set z : Fin E.numCoords → HahnRing κ := fun l => ψφ (E.coord l) - y (E.coord l) with hz
  have hzμ : ∀ l, z l ∈ Ideal.span {t ^ μ} := by
    intro l
    by_cases hl : l ∈ Set.range J
    · obtain ⟨j, rfl⟩ := hl
      rw [hz]; dsimp only; rw [hzJ j]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
    · rw [hz]; dsimp only; rw [hzoff l hl]; exact Ideal.zero_mem _
  have hsq : Ideal.span (Set.range z) ^ 2 ⊔ Ideal.span {t ^ N} ≤ Ideal.span {t ^ (2 * μ)} := by
    refine sup_le ?_ (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow t hμN))
    have h1 : Ideal.span (Set.range z) ≤ Ideal.span {t ^ μ} :=
      Ideal.span_le.2 (by rintro _ ⟨l, rfl⟩; exact hzμ l)
    calc Ideal.span (Set.range z) ^ 2 ≤ Ideal.span {t ^ μ} ^ 2 := Ideal.pow_right_mono h1 2
      _ = Ideal.span {t ^ (2 * μ)} := by rw [Ideal.span_singleton_pow, ← pow_mul, mul_comm]
  let M' : Matrix (Fin E.codim) (Fin E.codim) (HahnRing κ) := (E.jacobianMatrix g J).map y
  have hM' : ∀ i j, M' i j = y (E.derivation (J j) (g i)) := fun _ _ => rfl
  have hv : ∀ i, y (g i) + t ^ μ * (M'.mulVec ζ) i ∈ Ideal.span {t ^ (2 * μ)} := by
    intro i
    have h1 := hsq (htay (g i) N)
    have hsum : ∑ l, z l * y (E.derivation l (g i)) = t ^ μ * (M'.mulVec ζ) i := by
      rw [sum_eq_sum_embedding J (fun l => z l * y (E.derivation l (g i))) (fun l hl => by
        simp only [hz]; rw [hzoff l hl, zero_mul])]
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, hM']
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hz]; rw [hzJ j]; ring
    rw [hsum] at h1
    have h2 : ψφ (g i) ∈ Ideal.span {t ^ (2 * μ)} :=
      Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow t hμN) (hgN i)
    convert Ideal.sub_mem _ h2 h1 using 1
    ring
  have hdet : y (E.jacobianDet g J) = M'.det := RingHom.map_det (y : A →+* HahnRing κ) (E.jacobianMatrix g J)
  have hadj : ∀ i j, y ((E.jacobianMatrix g J).adjugate i j) = M'.adjugate i j := fun i j => by
    have := RingHom.map_adjugate (y : A →+* HahnRing κ) (E.jacobianMatrix g J)
    exact congrFun (congrFun this i) j
  have hnv' : ∀ i, y (E.newtonVector g J i) = (M'.adjugate.mulVec (fun j => y (g j))) i := by
    intro i
    simp only [EtaleCoordinateChart.newtonVector, Matrix.mulVec, dotProduct, map_sum, map_mul, hadj]
  set v : Fin E.codim → HahnRing κ := fun i => y (g i) + t ^ μ * (M'.mulVec ζ) i with hvdef
  have hAv : ∀ i, (M'.adjugate.mulVec v) i = y (E.jacobianDet g J) * t ^ μ * (e₀ i + ζ i) := by
    intro i
    have hv_eq : v = (fun i => y (g i)) + t ^ μ • M'.mulVec ζ := by
      funext i; simp [hvdef, smul_eq_mul]
    have hd : M'.adjugate.mulVec (M'.mulVec ζ) = M'.det • ζ := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul]
      funext j
      simp [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.one_apply]
    rw [hv_eq, Matrix.mulVec_add, Matrix.mulVec_smul, hd, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, ← hnv',
      hnv, ← hdet, smul_eq_mul, smul_eq_mul]
    ring
  have hmemv : ∀ i, (M'.adjugate.mulVec v) i ∈ Ideal.span {t ^ (2 * μ)} := fun i => by
    simp only [Matrix.mulVec, dotProduct]
    exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hv j)
  intro i
  have hτ : 0 < hahnNorm t := norm_pos ht0
  have h3 := (mem_span_pow_iff_norm_le ht0 _ _).1 (hAv i ▸ hmemv i)
  rw [hahnNorm_mul, hahnNorm_mul, _root_.Desingularization.FunctorialResolution.FormalTubes.ArcApproximation.norm_pow] at h3
  rw [mem_span_pow_iff_norm_le ht0, add_comm]
  by_contra hW
  push Not at hW
  have e2 : hahnNorm t ^ (2 * μ) = hahnNorm t ^ h * hahnNorm t ^ μ * hahnNorm t ^ (μ - h) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have hpos : 0 < hahnNorm t ^ h * hahnNorm t ^ μ := mul_pos (pow_pos hτ _) (pow_pos hτ _)
  have : hahnNorm t ^ h * hahnNorm t ^ μ * hahnNorm t ^ (μ - h) < hahnNorm (y (E.jacobianDet g J)) * hahnNorm t ^ μ * hahnNorm (e₀ i + ζ i) :=
    calc _ < hahnNorm t ^ h * hahnNorm t ^ μ * hahnNorm (e₀ i + ζ i) := mul_lt_mul_of_pos_left hW hpos
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hδ (pow_pos hτ _).le) (hahnNorm_nonneg _)
  linarith

end ArcApproximation

open ArcApproximation HahnNorm in
theorem unique_hahnSeries_point_lift_of_newton (hNF : NewtonLemmaForFamilies.{u}) (hFJ : FittingIdealEqJacobian.{u}) (_hOF : HahnNormProperties.{u}) : UniqueNearestFamilyArc.{u} := by
  intro k B A _ _ _ _ _ F h₃ hh₃ E κ _ _ y n N _ hhn hnN h2n hI
  refine ⟨exists_jacobian_minor_norm_ge hFJ E y (by omega) hI, ?_⟩
  intro g J hg hδ
  set t := y.toAlgHom E.parameter with ht
  have ht0 : t ≠ 0 := y.parameter_ne_zero
  have ht1 : hahnNorm t < 1 := y.hahnNorm_parameter_lt_one
  have htc : IsAdicCompleteNonZeroDivisor (HahnRing κ) t := isAdicCompleteNonZeroDivisor_of_hahnNorm_lt_one ht0 ht1
  set μ := n - F.fittingExponent with hμ
  have hδ0 : y.toAlgHom (E.jacobianDet g J) ≠ 0 := fun h0 => by
    rw [h0, hahnNorm_zero] at hδ; exact (pow_pos (norm_pos ht0) _).not_ge hδ
  obtain ⟨δ', hδ'⟩ : y.toAlgHom (E.jacobianDet g J) ∣ t ^ F.fittingExponent := (dvd_iff_hahnNorm_le hδ0).2 (by rw [_root_.Desingularization.FunctorialResolution.FormalTubes.ArcApproximation.norm_pow]; exact hδ)
  have hgI : ∀ i, y.toAlgHom (g i) ∈ Ideal.span {t ^ n} := fun i =>
    (mem_span_pow_iff_norm_le ht0 n _).2 ((norm_apply_le_sup y (SetLike.mem_coe.2 (hg i))).trans hI)
  have hnv : ∀ i, ∃ e, y.toAlgHom (E.newtonVector g J i) = y.toAlgHom (E.jacobianDet g J) * t ^ μ * e := by
    intro i
    have hm : y.toAlgHom (E.newtonVector g J i) ∈ Ideal.span {t ^ n} := by
      simp only [EtaleCoordinateChart.newtonVector, Matrix.mulVec, dotProduct, map_sum, map_mul]
      exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hgI j)
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 hm
    refine ⟨δ' * c, ?_⟩
    rw [hc, show n = F.fittingExponent + μ by omega, pow_add, hδ']
    ring
  choose e₀ he₀ using hnv
  have hIM : ∀ a ∈ E.vanishingIdeal n, y.toAlgHom a ∈ Ideal.span {t ^ n} := by
    intro a ha
    obtain ⟨a', ha'⟩ := exists_sub_pow_mul_mem_preimageIdeal E hnN ha
    have h1 : y.toAlgHom (a - E.parameter ^ n * a') ∈ Ideal.span {t ^ n} :=
      (mem_span_pow_iff_norm_le ht0 n _).2 ((norm_apply_le_sup y (SetLike.mem_coe.2 ha')).trans hI)
    have e : y.toAlgHom a = y.toAlgHom (a - E.parameter ^ n * a') + t ^ n * y.toAlgHom a' := by
      rw [map_sub, map_mul, map_pow]; ring
    rw [e]
    exact Ideal.add_mem _ h1 (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  obtain ⟨ζ₀, ⟨hζ₀e, ψ₀, hψ₀T, hψ₀J, hψ₀off, hψ₀mod⟩, hζuniq⟩ :=
    hNF k B A F h₃ hh₃ E (HahnRing κ) y.toAlgHom N n μ F.fittingExponent g J δ' e₀ htc hg hδ'.symm (by omega) (by omega) (by omega)
      (by omega) hnN (fun i => he₀ i) hIM
  have key : ∀ P : HahnArc k κ B F.parameter, P.toAlgHom F.parameter = t → (∀ i, i ∉ Set.range J → P.toAlgHom (E.restriction (E.coord i)) = y.toAlgHom (E.coord i)) →
      arcDist E.coord y.toAlgHom (P.toAlgHom.comp E.restriction) ≤ hahnNorm t ^ μ →
      ∃ ζ : Fin E.codim → HahnRing κ, (∀ i, ζ i + e₀ i ∈ Ideal.span {t ^ (μ - F.fittingExponent)}) ∧
        (∀ j, (P.toAlgHom.comp E.restriction) (E.coord (J j)) = y.toAlgHom (E.coord (J j)) + t ^ μ * ζ j) ∧
        ∀ a, (P.toAlgHom.comp E.restriction) a - y.toAlgHom a ∈ Ideal.span {t} := by
    intro P hPT hPoff hPd
    have hsr : SameResidues y.toAlgHom (P.toAlgHom.comp E.restriction) :=
      sameResidue_of_dist_lt_one E.coord _ _ (lt_of_le_of_lt hPd (pow_lt_one₀ (hahnNorm_nonneg _) ht1 (by omega)))
    have hzl : ∀ l, (P.toAlgHom.comp E.restriction) (E.coord l) - y.toAlgHom (E.coord l) ∈ Ideal.span {t ^ μ} := fun l => by
      rw [mem_span_pow_iff_norm_le ht0, ← hahnNorm_neg, neg_sub]
      exact (norm_sub_le_dist E.coord _ _ hsr l).trans hPd
    have hzt : ∀ l, (P.toAlgHom.comp E.restriction) (E.coord l) - y.toAlgHom (E.coord l) ∈ Ideal.span {t} := fun l =>
      Ideal.span_singleton_le_span_singleton.2 (dvd_pow_self t (by omega)) (hzl l)
    obtain ⟨hmod, htay⟩ := sub_mem_span_and_taylor_of_coordinates E y.toAlgHom P.toAlgHom ht0 ht1 hPT hsr hzt
    have hζ : ∀ j, ∃ ζ, (P.toAlgHom.comp E.restriction) (E.coord (J j)) - y.toAlgHom (E.coord (J j)) = t ^ μ * ζ := fun j =>
      Ideal.mem_span_singleton.1 (hzl (J j))
    choose ζ hζ using hζ
    refine ⟨ζ, ?_, fun j => by rw [← hζ j]; ring, hmod⟩
    refine correction_mem_span_of_taylor E y.toAlgHom (P.toAlgHom.comp E.restriction) g J ζ e₀ ht0 (by omega : F.fittingExponent ≤ μ) (by omega : 2 * μ ≤ N)
      (fun i => ?_) hζ (fun l hl => by rw [AlgHom.comp_apply, hPoff l hl, sub_self]) htay hδ (fun i => he₀ i)
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (mem_preimageIdeal_iff.1 (hg i))
    rw [AlgHom.comp_apply, hc, map_mul, map_pow, hPT]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  have hψ₀F : ψ₀ F.parameter = t := by
    have := hψ₀T; rwa [AlgHom.comp_apply, E.restriction_parameter] at this
  let P₀ : HahnArc k κ B F.parameter := ⟨ψ₀, by rw [hψ₀F]; exact ht0, by rw [hψ₀F]; exact ht1⟩
  have hdist₀ : arcDist E.coord y.toAlgHom (ψ₀.comp E.restriction) ≤ hahnNorm t ^ μ := by
    refine dist_le E.coord y.toAlgHom (ψ₀.comp E.restriction)
      (sameResidue_of_sub_mem_span ht1 _ _ (fun a => by rw [← neg_sub]; exact neg_mem (hψ₀mod a)))
      (pow_nonneg (hahnNorm_nonneg _) _) (fun i => ?_)
    by_cases hi : i ∈ Set.range J
    · obtain ⟨j, rfl⟩ := hi
      rw [hψ₀J j, sub_add_cancel_left, hahnNorm_neg, hahnNorm_mul, _root_.Desingularization.FunctorialResolution.FormalTubes.ArcApproximation.norm_pow]
      exact mul_le_of_le_one_right (pow_nonneg (hahnNorm_nonneg _) _) (hahnNorm_le_one _)
    · rw [hψ₀off i hi, sub_self, hahnNorm_zero]
      exact pow_nonneg (hahnNorm_nonneg _) _
  refine ⟨P₀, ⟨hψ₀F, fun i hi => hψ₀off i hi, hdist₀⟩, fun P hP => ?_⟩
  obtain ⟨hPT, hPoff, hPd⟩ := hP
  obtain ⟨ζ, hζe, hζJ, hζmod⟩ := key P hPT hPoff hPd
  have hζeq : ζ = ζ₀ := hζuniq ζ ⟨hζe, P.toAlgHom, by rw [AlgHom.comp_apply, E.restriction_parameter, hPT], hζJ,
    fun i hi => by rw [AlgHom.comp_apply, hPoff i hi], hζmod⟩
  have hcomp : P.toAlgHom.comp E.restriction = ψ₀.comp E.restriction := by
    refine Rigidity.eq_of_sameResidues E _ _ (by rw [AlgHom.comp_apply, AlgHom.comp_apply, E.restriction_parameter, hPT, hψ₀F])
      (fun l => ?_) (fun a => (residue_eq_of_sub_mem_span ht1 (hζmod a)).trans (residue_eq_of_sub_mem_span ht1 (hψ₀mod a)).symm)
    by_cases hl : l ∈ Set.range J
    · obtain ⟨j, rfl⟩ := hl
      rw [hζJ j, hψ₀J j, hζeq]
    · rw [hψ₀off l hl, AlgHom.comp_apply, hPoff l hl]
  exact HahnArc.ext_of_algHom_eq (algHom_eq_of_comp_eq E P.toAlgHom ψ₀ hcomp (by rw [hPT]; exact ht0) (by rw [hPT]; exact ht1))

end Desingularization.FunctorialResolution.FormalTubes
