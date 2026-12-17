import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.PositiveSpans
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.GoodSubdivision.GoodSubdivisions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.Multiplicity
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.PrimitiveVectors
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.StarCellMultiplicity
import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.PrimitiveRescaling
section

open scoped Classical

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.preimageOn (R : Finset (ℕ → ℚ)) (pr : (ℕ → ℚ) → (ℕ → ℚ)) (x : ℕ → ℚ) : ℕ → ℚ :=
  if h : ∃ r ∈ R, pr r = x then h.choose else x

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.preimageOn_apply_self {R : Finset (ℕ → ℚ)} {pr : (ℕ → ℚ) → (ℕ → ℚ)} (hinj : Set.InjOn pr R) {r : ℕ → ℚ} (hr : r ∈ R) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.preimageOn R pr (pr r) = r := by
  have h : ∃ r' ∈ R, pr r' = pr r := ⟨r, hr, rfl⟩
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.preimageOn
  rw [dif_pos h]
  exact hinj (Finset.mem_coe.mpr h.choose_spec.1) (Finset.mem_coe.mpr hr) h.choose_spec.2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.sum_image_eq_sum_preimageOn {R : Finset (ℕ → ℚ)} {pr : (ℕ → ℚ) → (ℕ → ℚ)} (hinj : Set.InjOn pr R)
    (F : (ℕ → ℚ) → (ℕ → ℚ) → (ℕ → ℚ)) :
    ∑ x ∈ R.image pr, F (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.preimageOn R pr x) x = ∑ r ∈ R, F r (pr r) := by
  rw [Finset.sum_image (fun x hx y hy h => hinj (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) h)]
  exact Finset.sum_congr rfl (fun r hr => by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.preimageOn_apply_self hinj hr])

variable {c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone} {κ : (ℕ → ℚ) → ℕ}

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.primitiveRescale (κ : (ℕ → ℚ) → ℕ) (r : ℕ → ℚ) : ℕ → ℚ := ((κ r : ℚ))⁻¹ • r

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.smul_primitiveRescale {r : ℕ → ℚ} (hk : 0 < κ r) : ((κ r : ℚ)) • _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.primitiveRescale κ r = r := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.primitiveRescale
  rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast hk.ne'), one_smul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.primitiveRescale_injOn {R : Finset (ℕ → ℚ)} (hli : LinearIndependent ℚ (fun r : R => (r : ℕ → ℚ)))
    (hk : ∀ r ∈ R, 0 < κ r) : Set.InjOn (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.primitiveRescale κ) R := by
  intro r hr r' hr' h
  by_contra hne
  have hr := Finset.mem_coe.mp hr
  have hr' := Finset.mem_coe.mp hr'
  have e : ∀ s ∈ R, ∑ x ∈ R, (if x = s then ((κ s : ℚ))⁻¹ else 0) • x = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.primitiveRescale κ s := fun s hs => by
    rw [Finset.sum_eq_single s (fun b _ hb => by simp [hb]) (fun h => absurd hs h)]
    simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.primitiveRescale]
  have hs : ∑ x ∈ R, (fun x => if x = r then ((κ r : ℚ))⁻¹ else 0) x • x =
      ∑ x ∈ R, (fun x => if x = r' then ((κ r' : ℚ))⁻¹ else 0) x • x := by
    dsimp only
    rw [e r hr, e r' hr', h]
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.coeff_eq_of_linearIndependent hli hs r hr
  rw [if_pos rfl, if_neg hne] at this
  have hk' : ((κ r : ℚ)) ≠ 0 := by exact_mod_cast (hk r hr).ne'
  exact hk' (inv_eq_zero.mp this)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.positiveSpan_image_primitiveRescale {R : Finset (ℕ → ℚ)} (hinj : Set.InjOn (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.primitiveRescale κ) R) (hk : ∀ r ∈ R, 0 < κ r) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.positiveSpan (R.image (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.primitiveRescale κ)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.positiveSpan R := by
  ext t
  constructor
  · rintro ⟨b, hb, rfl⟩
    refine ⟨fun r => b (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.primitiveRescale κ r) * ((κ r : ℚ))⁻¹, fun r hr => mul_nonneg (hb _ (Finset.mem_image_of_mem _ hr))
      (inv_nonneg.mpr (Nat.cast_nonneg _)), ?_⟩
    rw [Finset.sum_image (fun x hx y hy h => hinj (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) h)]
    exact Finset.sum_congr rfl (fun r _ => by dsimp only; rw [mul_smul]; rfl)
  · rintro ⟨a, ha, rfl⟩
    refine ⟨fun x => a (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.preimageOn R (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.primitiveRescale κ) x) * κ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.preimageOn R (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.primitiveRescale κ) x), fun x hx => ?_, ?_⟩
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
      dsimp only
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.preimageOn_apply_self hinj hr]
      exact mul_nonneg (ha r hr) (Nat.cast_nonneg _)
    · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.sum_image_eq_sum_preimageOn hinj (fun y x => (a y * κ y) • x)]
      exact Finset.sum_congr rfl (fun r hr => by rw [mul_smul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.smul_primitiveRescale (hk r hr)])

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.isLatticeCell_image_primitiveRescale {R : Finset (ℕ → ℚ)} (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.IsLatticeCell c R) (hk : ∀ r ∈ R, 0 < κ r ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.IsPrimitive c (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.primitiveRescale κ r)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.IsLatticeCell c (R.image (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.primitiveRescale κ)) := by
  obtain ⟨f, hinj, hf, hd⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.exists_enumeration_of_isLatticeCell hc
  have hfR : ∀ j, f j ∈ R := fun j => by rw [← hf]; exact Finset.mem_image_of_mem f (Finset.mem_univ j)
  have hmat : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.columnMatrix c.support (fun j => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.primitiveRescale κ (f j)) = Matrix.of (fun i j => ((κ (f j) : ℚ))⁻¹ * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.columnMatrix c.support f i j) := by
    ext i j
    simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.columnMatrix, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.primitiveRescale]
  have hd' : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.columnMatrix c.support (fun j => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.primitiveRescale κ (f j))).det ≠ 0 := by
    rw [hmat, Matrix.det_mul_row]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun j _ => inv_ne_zero ?_)) hd
    exact_mod_cast (hk _ (hfR j)).1.ne'
  have hli := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.linearIndependent_of_det_columnMatrix_ne_zero hd'
  have himg : Finset.univ.image (fun j => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.primitiveRescale κ (f j)) = R.image (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.primitiveRescale κ) := by
    rw [← hf, Finset.image_image]; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [← himg, Finset.card_image_of_injective _ hli.injective, Finset.card_univ, Fintype.card_coe]
  · intro x hx
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    refine ⟨(hk r hr).2.1, ?_⟩
    have hP := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.mem_positiveCone_of_isCell hc r hr
    refine ⟨fun j hj => by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.primitiveRescale, hP.1 j hj], fun j => ?_⟩
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.primitiveRescale, Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (hP.2 j)
  · rw [← himg]
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.linearIndependent_image_iff hli.injective).mpr hli

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.faces_generateLatticePoints_image_primitiveRescale {R : Finset (ℕ → ℚ)} (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.IsLatticeCell c R) (hk : ∀ r ∈ R, 0 < κ r ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.IsPrimitive c (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.primitiveRescale κ r))
    (hbd : ∀ R' ⊆ R, (∃ j ∈ c.support, ∀ r ∈ R', r j = 0) → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.GeneratesLatticePoints c R') :
    ∀ S ⊆ R.image (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.primitiveRescale κ), (∃ j ∈ c.support, ∀ r ∈ S, r j = 0) → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.GeneratesLatticePoints c S := by
  intro S hS ⟨j, hj, hz⟩
  have hinjR := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.primitiveRescale_injOn (κ := κ) hc.2.2 (fun r hr => (hk r hr).1)
  set T := R.filter (fun r => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.primitiveRescale κ r ∈ S)
  have hTR : T ⊆ R := Finset.filter_subset _ _
  have hinj : Set.InjOn (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.primitiveRescale κ) T := hinjR.mono (by intro x hx; exact hTR hx)
  have hTS : T.image (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.primitiveRescale κ) = S := by
    ext x
    constructor
    · intro hx
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp hr).2
    · intro hx
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp (hS hx)
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hr, hx⟩)
  have hTz : ∀ r ∈ T, r j = 0 := fun r hr => by
    have h1 := hz _ (Finset.mem_filter.mp hr).2
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.smul_primitiveRescale (hk r (hTR hr)).1]
    simp [h1]
  have hnb := hbd T hTR ⟨j, hj, hTz⟩
  intro t ht hts
  rw [← hTS, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.positiveSpan_image_primitiveRescale hinj (fun r hr => (hk r (hTR hr)).1)] at hts
  obtain ⟨n, hn⟩ := hnb t ht hts
  refine ⟨fun x => n (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.preimageOn T (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.primitiveRescale κ) x) * κ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.preimageOn T (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.primitiveRescale κ) x), ?_⟩
  rw [← hTS]
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.sum_image_eq_sum_preimageOn hinj (fun y x => ((n y * κ y : ℕ) : ℚ) • x)
  rw [this, hn]
  refine Finset.sum_congr rfl (fun r hr => ?_)
  push_cast
  rw [mul_smul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.smul_primitiveRescale (hk r (hTR hr)).1]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.PrimitiveRescaling
