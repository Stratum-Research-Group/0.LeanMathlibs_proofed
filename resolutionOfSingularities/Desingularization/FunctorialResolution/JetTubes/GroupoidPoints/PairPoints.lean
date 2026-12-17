import Desingularization.FunctorialResolution.JetTubes.JetSetup.CloseGroupoidPointProperty
import Desingularization.FunctorialResolution.FormalTubes.Rigidity.NormBalls
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.JetTubes.GroupoidPoints

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.FormalTubes.HahnNorm

noncomputable section

variable {κ : Type u} [Field κ]

def normLtOneIdeal : Ideal (HahnRing κ) where
  carrier := {x | hahnNorm x < 1}
  add_mem' := fun {a b} ha hb => lt_of_le_of_lt (hahnNorm_add_le_max a b) (max_lt ha hb)
  zero_mem' := by show hahnNorm (0 : HahnRing κ) < 1; rw [hahnNorm_zero]; exact zero_lt_one
  smul_mem' := fun c x hx => by
    show hahnNorm (c * x) < 1
    rw [hahnNorm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (hahnNorm_nonneg x) (hahnNorm_le_one c)) hx

lemma exists_isUnit_of_map_eq_top {R : Type*} [CommRing R] (f : R →+* HahnRing κ) (I : Ideal R)
    (h : Ideal.map f I = ⊤) : ∃ a ∈ I, IsUnit (f a) := by
  by_contra hne0
  have hne : ∀ a ∈ I, ¬ IsUnit (f a) := fun a ha hu => hne0 ⟨a, ha, hu⟩
  have hle : Ideal.map f I ≤ (normLtOneIdeal (κ := κ)) := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    show hahnNorm (f a) < 1
    exact lt_of_le_of_ne (hahnNorm_le_one _) (fun h1 => hne a ha (isUnit_iff_hahnNorm_eq_one.mpr h1))
  have h1 : (1 : HahnRing κ) ∈ (normLtOneIdeal (κ := κ)) := hle (h ▸ Submodule.mem_top)
  have h2 : hahnNorm (1 : HahnRing κ) < 1 := h1
  rw [hahnNorm_one] at h2
  exact lt_irrefl _ h2

lemma mem_span_of_norm_le {x lam : HahnRing κ} (hl : lam ≠ 0) (h : hahnNorm x ≤ hahnNorm lam) : x ∈ Ideal.span {lam} := by
  rw [Ideal.mem_span_singleton]
  exact (dvd_iff_hahnNorm_le hl).mpr h

lemma isUnit_of_sub_mem {x y lam : HahnRing κ} (hl : hahnNorm lam < 1) (hx : IsUnit x)
    (h : x - y ∈ Ideal.span {lam}) : IsUnit y := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h
  have hd : hahnNorm (x - y) < 1 := by
    rw [← hc, hahnNorm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (hahnNorm_nonneg lam) (hahnNorm_le_one c)) hl
  have hx1 : hahnNorm x = 1 := isUnit_iff_hahnNorm_eq_one.mp hx
  apply isUnit_iff_hahnNorm_eq_one.mpr
  refine le_antisymm (hahnNorm_le_one y) (not_lt.mp fun hy => ?_)
  have hxy : hahnNorm x ≤ max (hahnNorm (x - y)) (hahnNorm y) := by
    have := hahnNorm_add_le_max (x - y) y
    rwa [sub_add_cancel] at this
  rw [hx1] at hxy
  exact absurd hxy (not_le.mpr (max_lt hd hy))

lemma residue_eq_of_sub_mem {x y lam : HahnRing κ} (hl : hahnNorm lam < 1) (h : x - y ∈ Ideal.span {lam}) : residue x = residue y := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h
  have hd : hahnNorm (x - y) < 1 := by
    rw [← hc, hahnNorm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (hahnNorm_nonneg lam) (hahnNorm_le_one c)) hl
  have h0 : residue (x - y) = 0 := residue_eq_zero_iff.mpr hd
  have hsum := residue_add (x - y) y
  rw [sub_add_cancel, h0, zero_add] at hsum
  exact hsum

lemma norm_le_of_mem_span {x lam : HahnRing κ} (h : x ∈ Ideal.span {lam}) : hahnNorm x ≤ hahnNorm lam := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp h
  rw [hahnNorm_mul]
  exact mul_le_of_le_one_left (hahnNorm_nonneg lam) (hahnNorm_le_one c)

lemma norm_pow (x : HahnRing κ) (n : ℕ) : hahnNorm (x ^ n) = hahnNorm x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, hahnNorm_one]
  | succ n ih => rw [pow_succ, pow_succ, hahnNorm_mul, ih]

lemma span_eq_top_of_one_le_norm {lam : HahnRing κ} (h : ¬ hahnNorm lam < 1) : Ideal.span {lam} = ⊤ := by
  have h1 : hahnNorm lam = 1 := le_antisymm (hahnNorm_le_one lam) (not_lt.mp h)
  exact Ideal.span_singleton_eq_top.mpr (isUnit_iff_hahnNorm_eq_one.mpr h1)

section

variable {k : Type u} [Field k] {R : Type u} [CommRing R] [Algebra k R] {r : ℕ} {D : Type u} [CommRing D]
  [Algebra k D]

def pairPointPoly (σ σ' : R →ₐ[k] D) (g : Matrix (Fin r) (Fin r) D) :
    MvPolynomial (Fin r × Fin r) (TensorProduct k R R) →+* D :=
  MvPolynomial.eval₂Hom (Algebra.TensorProduct.productMap σ σ').toRingHom (fun ij => g ij.1 ij.2)

lemma pairPointPoly_det (σ σ' : R →ₐ[k] D) (g : Matrix (Fin r) (Fin r) D) :
    pairPointPoly σ σ' g (genericMatrixPolynomial k R r).det = g.det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [pairPointPoly, genericMatrixPolynomial]

def pairPoint (σ σ' : R →ₐ[k] D) (g : Matrix (Fin r) (Fin r) D) (hg : IsUnit g.det) : FrameGroupoidRing k R r →+* D :=
  IsLocalization.Away.lift (genericMatrixPolynomial k R r).det (g := pairPointPoly σ σ' g) (by rw [pairPointPoly_det]; exact hg)

lemma source_pairPoint (σ σ' : R →ₐ[k] D) (g : Matrix (Fin r) (Fin r) D) (hg : IsUnit g.det) :
    pointSource (pairPoint σ σ' g hg) = σ.toRingHom := by
  ext a
  simp [pointSource, sourceMap, pairPoint, pairPointPoly, IsLocalization.Away.lift_eq]

lemma target_pairPoint (σ σ' : R →ₐ[k] D) (g : Matrix (Fin r) (Fin r) D) (hg : IsUnit g.det) :
    pointTarget (pairPoint σ σ' g hg) = σ'.toRingHom := by
  ext a
  simp [pointTarget, targetMap, pairPoint, pairPointPoly, IsLocalization.Away.lift_eq]

lemma matrix_pairPoint (σ σ' : R →ₐ[k] D) (g : Matrix (Fin r) (Fin r) D) (hg : IsUnit g.det) :
    pointMatrix (pairPoint σ σ' g hg) = g := by
  ext i j
  show pairPoint σ σ' g hg
      (algebraMap _ (FrameGroupoidRing k R r) ((genericMatrixPolynomial k R r) i j)) = g i j
  rw [pairPoint, IsLocalization.Away.lift_eq]
  simp [pairPointPoly, genericMatrixPolynomial]

lemma pairPoint_algebraMap (σ σ' : R →ₐ[k] D) (g : Matrix (Fin r) (Fin r) D) (hg : IsUnit g.det) (c : k) :
    pairPoint σ σ' g hg (algebraMap k (FrameGroupoidRing k R r) c) = algebraMap k D c := by
  rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin r × Fin r) (TensorProduct k R R))
    (FrameGroupoidRing k R r) c]
  simp [pairPoint, pairPointPoly, IsLocalization.Away.lift_eq, MvPolynomial.algebraMap_apply]

end

end

end Desingularization.FunctorialResolution.JetTubes.GroupoidPoints
