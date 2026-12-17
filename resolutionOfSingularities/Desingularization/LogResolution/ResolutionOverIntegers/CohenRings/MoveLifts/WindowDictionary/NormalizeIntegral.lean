import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.NonUnitsIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.CenterUnderRestriction
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

namespace LiftConstOnBlowupTransfer

section
variable {Λ KV Kh : Type u} [CommRing Λ] [Field KV] [Algebra Λ KV] [Field Kh] [Algebra Λ Kh]

theorem mem_normalize_iff {L : Type u} [Field L] [Algebra Λ L] {A : Subalgebra Λ L} {x : L} :
    x ∈ normalization A ↔ IsIntegral A x := by
  refine ⟨fun hx => ?_, fun hx => Algebra.subset_adjoin hx⟩
  induction hx using Algebra.adjoin_induction with
  | mem y hy => exact hy
  | algebraMap r => rw [IsScalarTower.algebraMap_apply Λ A L]; exact isIntegral_algebraMap
  | add a b _ _ ha hb => exact ha.add hb
  | mul a b _ _ ha hb => exact ha.mul hb

theorem mem_normalization_of_isIntegral (A : Subalgebra Λ Kh) (x : Kh) (hx : IsIntegral (normalization A) x) : x ∈ normalization A := by
  refine mem_normalize_iff.2 ?_
  let _ : Algebra A (normalization A) :=
    (Subalgebra.inclusion fun y hy => mem_normalize_iff.2
      (isIntegral_algebraMap (R := A) (x := (⟨y, hy⟩ : A)))).toRingHom.toAlgebra
  have : IsScalarTower A (normalization A) Kh := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsIntegral A (normalization A) :=
    ⟨fun y => (isIntegral_algebraMap_iff (B := Kh)).1 (mem_normalize_iff.1 y.2)⟩
  exact isIntegral_trans x hx

theorem le_normalize (A : Subalgebra Λ KV) : A ≤ normalization A := fun x hx =>
  mem_normalize_iff.2 (isIntegral_algebraMap (R := A) (x := (⟨x, hx⟩ : A)))

theorem isIntegral_of_le {B C : Subalgebra Λ KV} (h : B ≤ C) {x : KV} (hx : IsIntegral B x) : IsIntegral C x :=
  IsIntegral.map_of_comp_eq (Subalgebra.inclusion h).toRingHom (RingHom.id KV) (by ext; rfl) hx

theorem mem_comap_of_isIntegral (ι : KV →ₐ[Λ] Kh) {R : Subalgebra Λ Kh} (hR : ∀ x : Kh, IsIntegral R x → x ∈ R) (x : KV)
    (hx : IsIntegral (R.comap ι) x) : x ∈ R.comap ι := by
  let φ : R.comap ι →ₐ[Λ] R := (ι.comp (R.comap ι).val).codRestrict R (fun y => y.2)
  exact hR (ι x) (IsIntegral.map_of_comp_eq φ.toRingHom ι.toRingHom (by ext; rfl) hx)

theorem exists_mem_normalizedBlowup_dominated (ι : KV →ₐ[Λ] Kh) (V : PointSpace Λ KV) (I : IdealSheaf Λ KV) (Xh : PointSpace Λ Kh) {R' : Subalgebra Λ Kh}
    (hR' : R' ∈ normalizedBlowup Xh (LiftNormAndSncPrincipalTransfer.extendIdealSheaf ι V I)) :
    ∃ R ∈ normalizedBlowup V I, (∀ x ∈ R, ι x ∈ R') ∧ ∀ x ∈ nonUnitsIn R, ι x ∈ nonUnitsIn R' := by
  obtain ⟨S, -, j', hj', hj'0, A', hA', hRA', dRS⟩ := hR'
  obtain ⟨p', hp', rfl⟩ := hRA'
  have hAR : A' ≤ localizationAt A' p' := HasUntiltCenterOfBlowupPointOfFrobeniusLiftBase.le_localizationAt A' p'
  have hnormA : ∀ x : Kh, IsIntegral A' x → x ∈ A' := by rw [hA']; exact mem_normalization_of_isIntegral _
  have hnorm : ∀ x : Kh, IsIntegral (localizationAt A' p') x → x ∈ localizationAt A' p' := HasUntiltCenterOfBlowupPointOfFrobeniusLiftBase.mem_localizationAt_of_isIntegral hp' hnormA
  have hdiv : ∀ f ∈ LiftNormAndSncPrincipalTransfer.extendIdealSheaf ι V I S, f / j' ∈ localizationAt A' p' := fun f hf => hAR (by
    rw [hA']; exact le_normalize _ (Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩)))
  have hgen : ∀ T ∈ V, Dominates (S.comap ι) T → ∀ g ∈ I T, ι g ∈ LiftNormAndSncPrincipalTransfer.extendIdealSheaf ι V I S :=
    fun T hT d g hg => Submodule.subset_span ⟨g, Submodule.subset_span ⟨T, hT, d, hg⟩, rfl⟩
  have key : ∃ T ∈ V, Dominates (S.comap ι) T ∧ ∃ g ∈ I T, IsUnitIn (localizationAt A' p') (ι g / j') := by
    by_contra hno
    have hall : ∀ T ∈ V, Dominates (S.comap ι) T → ∀ g ∈ I T, ι g / j' ∈ nonUnitsIn (localizationAt A' p') :=
      fun T hT d g hg => ⟨hdiv _ (hgen T hT d g hg), fun hU => hno ⟨T, hT, d, g, hg, hU⟩⟩
    have hpull : ∀ h ∈ pullback V I (S.comap ι), ι h * j'⁻¹ ∈ nonUnitsIn (localizationAt A' p') := by
      intro h hh
      change h ∈ Submodule.span (S.comap ι) _ at hh
      induction hh using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨T, hT, d, hy⟩ := hy
        have := hall T hT d y hy
        rwa [div_eq_mul_inv] at this
      | zero => rw [map_zero, zero_mul]; exact ⟨zero_mem _, fun h => h.2.1 rfl⟩
      | add a b _ _ ha hb => rw [map_add, add_mul]; exact add_mem_nonUnitsIn hp' ha hb
      | smul s a _ ha =>
        have e : s • a = (s : KV) * a := rfl
        rw [e, map_mul, mul_assoc]
        exact mul_mem_nonUnitsIn hp' (dRS.1 s.2) ha
    have hup : ∀ f ∈ LiftNormAndSncPrincipalTransfer.extendIdealSheaf ι V I S, f * j'⁻¹ ∈ nonUnitsIn (localizationAt A' p') := by
      intro f hf
      change f ∈ Submodule.span S _ at hf
      induction hf using Submodule.span_induction with
      | mem y hy => obtain ⟨h, hh, rfl⟩ := hy; exact hpull h hh
      | zero => rw [zero_mul]; exact ⟨zero_mem _, fun h => h.2.1 rfl⟩
      | add a b _ _ ha hb => rw [add_mul]; exact add_mem_nonUnitsIn hp' ha hb
      | smul s a _ ha =>
        have e : s • a = (s : Kh) * a := rfl
        rw [e, mul_assoc]
        exact mul_mem_nonUnitsIn hp' (dRS.1 s.2) ha
    have h1 := hup j' hj'
    rw [mul_inv_cancel₀ hj'0] at h1
    exact h1.2 ⟨one_mem _, one_ne_zero, by simp⟩
  obtain ⟨T, hT, dT, g, hg, hU⟩ := key
  have hιg0 : ι g ≠ 0 := fun h => hU.2.1 (by rw [h, zero_div])
  have hg0 : g ≠ 0 := fun h => hιg0 (by rw [h, map_zero])
  have hquot : ∀ f ∈ I T, ι f / ι g ∈ localizationAt A' p' := by
    intro f hf
    have e : ι f / ι g = (ι f / j') * (ι g / j')⁻¹ := by field_simp
    rw [e]
    exact (localizationAt A' p').mul_mem (hdiv _ (hgen T hT dT f hf)) hU.2.2
  set A := normalization (Algebra.adjoin Λ ((T : Set KV) ∪ (fun f => f / g) '' I T)) with hAdef
  have hAι : ∀ x ∈ A, ι x ∈ localizationAt A' p' := by
    have hB : Algebra.adjoin Λ ((T : Set KV) ∪ (fun f => f / g) '' I T) ≤ (localizationAt A' p').comap ι := by
      refine Algebra.adjoin_le ?_
      rintro x (hx | ⟨f, hf, rfl⟩)
      · exact dRS.1 (dT.1 hx)
      · change ι (f / g) ∈ localizationAt A' p'
        rw [map_div₀]; exact hquot f hf
    have hA : A ≤ (localizationAt A' p').comap ι :=
      Algebra.adjoin_le fun x hx => mem_comap_of_isIntegral ι hnorm x (isIntegral_of_le hB hx)
    exact fun x hx => hA hx
  let φA : A →ₐ[Λ] localizationAt A' p' := (ι.comp A.val).codRestrict _ (fun y => hAι y y.2)
  haveI := nonUnitsIdeal_isPrime hp'
  let p : Ideal A := (nonUnitsIdeal hp').comap φA
  have hp : p.IsPrime := Ideal.comap_isPrime _ _
  have hmemp : ∀ a : A, a ∈ p ↔ ι a ∈ nonUnitsIn (localizationAt A' p') := fun a => Iff.rfl
  have h1 : ∀ x ∈ localizationAt A p, ι x ∈ localizationAt A' p' := by
    intro x hx
    obtain ⟨a, b, hb, rfl⟩ := (HasUntiltCenterOfBlowupPointOfFrobeniusLiftBase.mem_localizationAt_iff hp).1 hx
    have hbU : IsUnitIn (localizationAt A' p') (ι b) := isUnitIn_of_not_mem_nonUnitsIn (hAι b b.2) (fun h => hb ((hmemp b).2 h))
    rw [map_div₀, div_eq_mul_inv]
    exact (localizationAt A' p').mul_mem (hAι a a.2) hbU.2.2
  refine ⟨localizationAt A p, ⟨T, hT, g, hg, hg0, A, rfl, ⟨p, hp, rfl⟩, ?_⟩, h1, ?_⟩
  · refine ⟨fun x hx => HasUntiltCenterOfBlowupPointOfFrobeniusLiftBase.le_localizationAt A p (le_normalize _ (Algebra.subset_adjoin (Or.inl hx))), ?_⟩
    rintro y ⟨hyT, hyU⟩
    have hyR : y ∈ localizationAt A p := HasUntiltCenterOfBlowupPointOfFrobeniusLiftBase.le_localizationAt A p (le_normalize _ (Algebra.subset_adjoin (Or.inl hyT)))
    refine ⟨hyR, fun hU' => ?_⟩
    have hnS : ι y ∈ nonUnitsIn S := by
      have := dT.2 ⟨hyT, hyU⟩
      exact ⟨this.1, fun h => this.2 ((LiftNormAndSncPrincipalTransfer.isUnitIn_comap_iff ι S y).2 h)⟩
    have hnR := dRS.2 hnS
    apply hnR.2
    refine ⟨h1 y hyR, fun h => hU'.2.1 ((map_eq_zero ι).1 h), ?_⟩
    rw [← map_inv₀]
    exact h1 _ hU'.2.2
  · rintro x ⟨hx, hxU⟩
    refine ⟨h1 x hx, fun hU' => hxU ?_⟩
    obtain ⟨a, b, hb, rfl⟩ := (HasUntiltCenterOfBlowupPointOfFrobeniusLiftBase.mem_localizationAt_iff hp).1 hx
    have hbU : IsUnitIn (localizationAt A' p') (ι b) := isUnitIn_of_not_mem_nonUnitsIn (hAι b b.2) (fun h => hb ((hmemp b).2 h))
    have hb0 : (b : KV) ≠ 0 := coe_ne_zero_of_not_mem hb
    have ea : ι a = ι ((a : KV) / b) * ι b := by rw [← map_mul, div_mul_cancel₀ _ hb0]
    have haU : IsUnitIn (localizationAt A' p') (ι a) := by rw [ea]; exact isUnitIn_mul hU' hbU
    have hap : a ∉ p := fun h => ((hmemp a).1 h).2 haU
    exact isUnitIn_of_not_mem_nonUnitsIn hx (fun h => hap ((div_mem_nonUnitsIn_iff hp a b hb).1 h))

end

end LiftConstOnBlowupTransfer

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
