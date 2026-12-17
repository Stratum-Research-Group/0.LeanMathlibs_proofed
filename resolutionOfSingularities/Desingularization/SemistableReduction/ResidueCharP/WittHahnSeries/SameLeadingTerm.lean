import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.TeichmullerNormDefs

open scoped nonZeroDivisors

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
namespace TeichmullerSeries

namespace SeriesFiltration

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F]

def SameLeadingTerm (x y : F) : Prop := x ≠ 0 ∧ ‖y - x‖ < ‖x‖

theorem SameLeadingTerm.norm_eq {x y : F} (h : SameLeadingTerm x y) : ‖y‖ = ‖x‖ := by
  apply le_antisymm
  · have h1 := IsUltrametricDist.norm_add_le_max (y - x) x
    rw [sub_add_cancel] at h1
    exact h1.trans (max_le h.2.le le_rfl)
  · by_contra hcon
    have h1 := IsUltrametricDist.norm_add_le_max y (x - y)
    rw [add_sub_cancel, norm_sub_rev x y] at h1
    exact absurd (lt_of_le_of_lt h1 (max_lt (not_le.1 hcon) h.2)) (lt_irrefl _)

theorem SameLeadingTerm.ne_zero {x y : F} (h : SameLeadingTerm x y) : y ≠ 0 := by
  rw [← norm_pos_iff, h.norm_eq]; exact norm_pos_iff.2 h.1

theorem SameLeadingTerm.refl {x : F} (h : x ≠ 0) : SameLeadingTerm x x :=
  ⟨h, by rw [sub_self, norm_zero]; exact norm_pos_iff.2 h⟩

theorem SameLeadingTerm.mul {x y x' y' : F} (h : SameLeadingTerm x y) (h' : SameLeadingTerm x' y') : SameLeadingTerm (x * x') (y * y') := by
  refine ⟨mul_ne_zero h.1 h'.1, ?_⟩
  have e1 : y * y' - x * x' = y * (y' - x') + (y - x) * x' := by ring
  have hx : 0 < ‖x‖ := norm_pos_iff.2 h.1
  have hx' : 0 < ‖x'‖ := norm_pos_iff.2 h'.1
  rw [e1, norm_mul x x']
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
  · rw [norm_mul, h.norm_eq]; exact mul_lt_mul_of_pos_left h'.2 hx
  · rw [norm_mul]; exact mul_lt_mul_of_pos_right h.2 hx'

theorem SameLeadingTerm.inv {x y : F} (h : SameLeadingTerm x y) : SameLeadingTerm x⁻¹ y⁻¹ := by
  refine ⟨inv_ne_zero h.1, ?_⟩
  have hy := h.ne_zero
  have hx : 0 < ‖x‖ := norm_pos_iff.2 h.1
  have e1 : y⁻¹ - x⁻¹ = (x - y) * (x⁻¹ * y⁻¹) := by
    rw [sub_mul, ← mul_assoc, mul_inv_cancel₀ h.1, one_mul, mul_comm x⁻¹ y⁻¹, ← mul_assoc,
      mul_inv_cancel₀ hy, one_mul]
  rw [e1, norm_mul, norm_mul, norm_inv, norm_inv, h.norm_eq, norm_sub_rev]
  calc ‖y - x‖ * (‖x‖⁻¹ * ‖x‖⁻¹) < ‖x‖ * (‖x‖⁻¹ * ‖x‖⁻¹) :=
        mul_lt_mul_of_pos_right h.2 (mul_pos (inv_pos.2 hx) (inv_pos.2 hx))
    _ = ‖x‖⁻¹ := by rw [← mul_assoc, mul_inv_cancel₀ hx.ne', one_mul]

theorem SameLeadingTerm.div {x y x' y' : F} (h : SameLeadingTerm x y) (h' : SameLeadingTerm x' y') : SameLeadingTerm (x / x') (y / y') := by
  rw [div_eq_mul_inv, div_eq_mul_inv]; exact h.mul h'.inv

end

open Polynomial in
theorem sameLeadingTerm_eval₂_of_norm_sub_lt {F : Type u} [NormedField F] [IsUltrametricDist F] (S : Subfield F) [IsAlgClosed S] (b b' : F)
    (hbb : ∀ c ∈ S, ‖b' - b‖ < ‖b - c‖) (P : Polynomial S) (hP : P ≠ 0) :
    SameLeadingTerm (eval₂RingHom S.subtype b P) (eval₂RingHom S.subtype b' P) := by
  have hlin : ∀ a : S, SameLeadingTerm (eval₂RingHom S.subtype b (Polynomial.X - Polynomial.C a))
      (eval₂RingHom S.subtype b' (Polynomial.X - Polynomial.C a)) := fun a => by
    have h1 := hbb a a.2
    have e : ∀ t : F, eval₂RingHom S.subtype t (Polynomial.X - Polynomial.C a) = t - a :=
      fun t => by simp
    rw [e, e]
    refine ⟨fun h0 => ?_, ?_⟩
    · rw [h0, norm_zero] at h1
      exact absurd h1 (not_lt.2 (norm_nonneg _))
    · rwa [sub_sub_sub_cancel_right]
  have hprod : ∀ s : Multiset (Polynomial S),
      (∀ Q ∈ s, SameLeadingTerm (eval₂RingHom S.subtype b Q) (eval₂RingHom S.subtype b' Q)) →
      SameLeadingTerm (eval₂RingHom S.subtype b s.prod) (eval₂RingHom S.subtype b' s.prod) := fun s hs =>
    Multiset.prod_induction (fun Q => SameLeadingTerm (eval₂RingHom S.subtype b Q) (eval₂RingHom S.subtype b' Q)) s
      (fun Q Q' h h' => by
        change SameLeadingTerm (eval₂RingHom S.subtype b (Q * Q')) (eval₂RingHom S.subtype b' (Q * Q'))
        rw [map_mul, map_mul]; exact h.mul h')
      (by
        change SameLeadingTerm (eval₂RingHom S.subtype b 1) (eval₂RingHom S.subtype b' 1)
        rw [map_one, map_one]; exact SameLeadingTerm.refl one_ne_zero) hs
  rw [(IsAlgClosed.splits P).eq_prod_roots, map_mul, map_mul]
  refine SameLeadingTerm.mul ?_ (hprod _ fun Q hQ => ?_)
  · have e : ∀ t : F, eval₂RingHom S.subtype t (Polynomial.C P.leadingCoeff) = (P.leadingCoeff : F) :=
      fun t => by simp
    rw [e, e]
    exact SameLeadingTerm.refl (by
      intro h0
      exact hP (leadingCoeff_eq_zero.1 (Subtype.ext h0)))
  · obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 hQ
    exact hlin a

open Polynomial in
theorem exists_ringEquiv_fixing_subfield_of_norm_sub_lt (h3 : ExistsRingEquivExtendingNearIdentity.{u}) {F : Type u} [NormedField F] [IsUltrametricDist F] [IsAlgClosed F] (hsph : SphericallyComplete F)
    (S : Subfield F) [IsAlgClosed S] (b b' : F) (hbb : ∀ c ∈ S, ‖b' - b‖ < ‖b - c‖) :
    ∃ ρ : F ≃+* F, (∀ x, x ≠ 0 → ‖ρ x - x‖ < ‖x‖) ∧ ρ b = b' ∧ ∀ c ∈ S, ρ c = c := by
  have hr := sameLeadingTerm_eval₂_of_norm_sub_lt S b b' hbb
  have hφ : (Polynomial S)⁰ ≤ F⁰.comap (eval₂RingHom S.subtype b) := fun P hP => by
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
    exact (hr P (mem_nonZeroDivisors_iff_ne_zero.1 hP)).1
  have hφ' : (Polynomial S)⁰ ≤ F⁰.comap (eval₂RingHom S.subtype b') := fun P hP => by
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
    exact (hr P (mem_nonZeroDivisors_iff_ne_zero.1 hP)).ne_zero
  let φ : RatFunc S →+* F := RatFunc.liftRingHom _ hφ
  let φ' : RatFunc S →+* F := RatFunc.liftRingHom _ hφ'
  have hrel : ∀ r : RatFunc S, r ≠ 0 → SameLeadingTerm (φ r) (φ' r) := fun r hr0 => by
    change SameLeadingTerm (RatFunc.liftRingHom _ hφ r) (RatFunc.liftRingHom _ hφ' r)
    rw [RatFunc.liftRingHom_apply, RatFunc.liftRingHom_apply]
    exact (hr _ (RatFunc.num_ne_zero hr0)).div (hr _ (RatFunc.denom_ne_zero r))
  let σ : φ.fieldRange →+* F := φ'.comp (φ.rangeRestrictFieldEquiv.symm : φ.fieldRange →+* RatFunc S)
  have hσ : ∀ r : RatFunc S, σ (φ.rangeRestrictFieldEquiv r) = φ' r := fun r => by
    change φ' (φ.rangeRestrictFieldEquiv.symm (φ.rangeRestrictFieldEquiv r)) = φ' r
    rw [RingEquiv.symm_apply_apply]
  obtain ⟨ρ, hρ1, hρ2⟩ := h3 F hsph φ.fieldRange σ (fun x hx => by
    obtain ⟨r, rfl⟩ := φ.rangeRestrictFieldEquiv.surjective x
    have hr0 : r ≠ 0 := fun h0 => hx (by rw [h0, map_zero])
    rw [hσ]
    exact (hrel r hr0).2)
  have hρ3 : ∀ r : RatFunc S, ρ (φ r) = φ' r := fun r => by
    rw [← hσ, ← hρ2]; rfl
  refine ⟨ρ, hρ1, ?_, fun c hc => ?_⟩
  · have e : ∀ (t : F) (h : (Polynomial S)⁰ ≤ F⁰.comap (eval₂RingHom S.subtype t)),
        RatFunc.liftRingHom _ h RatFunc.X = t := fun t h => by
      rw [RatFunc.liftRingHom_apply, RatFunc.num_X, RatFunc.denom_X]; simp
    have h4 := hρ3 RatFunc.X
    rwa [show φ RatFunc.X = b from e b hφ, show φ' RatFunc.X = b' from e b' hφ'] at h4
  · have e : ∀ (t : F) (h : (Polynomial S)⁰ ≤ F⁰.comap (eval₂RingHom S.subtype t)),
        RatFunc.liftRingHom _ h (RatFunc.C ⟨c, hc⟩) = c := fun t h => by
      rw [RatFunc.liftRingHom_apply, RatFunc.num_C, RatFunc.denom_C]; simp
    have h4 := hρ3 (RatFunc.C ⟨c, hc⟩)
    rwa [show φ (RatFunc.C ⟨c, hc⟩) = c from e b hφ,
      show φ' (RatFunc.C ⟨c, hc⟩) = c from e b' hφ'] at h4

end SeriesFiltration

open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.SeriesFiltration

theorem existsRingEquivMapsToOfCoeffAgree_of_nearIdentity (h3 : ExistsRingEquivExtendingNearIdentity.{u}) (hF2 : SphericallyCompleteOfField.{u}) (hF3 : IsAlgClosedOfIsAlgClosed.{u}) (hU : IsUltrametricDistOfField.{u}) (hExistsSubfieldCoeffSupportSet : ExistsSubfieldCoeffSupportSet.{u}) (hAC : SubfieldIsAlgClosed.{u}) (hT : NormSubLeIffTruncEq.{u}) :
    ExistsRingEquivMapsToOfCoeffAgree.{u} := by
  intro p _ e he κ _ _ _ _ _ A b b' l hA hbl _ hb'
  have := hU p e he κ
  have := hF3 p e he κ
  obtain ⟨S, hS⟩ := hExistsSubfieldCoeffSupportSet p e he κ ⊤ A (AddSubgroup.mem_top e) (fun a ha => by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (⟨a, ha⟩ : A) (Fact.out : p.Prime).pos
    exact ⟨z, z.2, congrArg Subtype.val hz⟩)
  have : IsAlgClosed S := hAC p e he κ ⊤ A S (AddSubgroup.mem_top e)
    (fun g _ n hn => ⟨g / n, AddSubgroup.mem_top _, by
      have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp⟩) hA hS
  have hmem : ∀ c, c ∈ S ↔ c ∈ (coeffSupportSet ⊤ A.toSubring : Set (TeichmullerSeries p e κ)) := fun c => by rw [← hS]; rfl
  obtain ⟨ρ, h1, h2, h4⟩ := exists_ringEquiv_fixing_subfield_of_norm_sub_lt h3 (hF2 p e he κ) S b b' (fun c hc => by
    have h5 : ‖b' - b‖ < Real.exp (-l) := ((hT p e he κ b' b l).2.2).2 hb'
    refine lt_of_lt_of_le h5 (not_lt.1 fun h6 => hbl ?_)
    rw [((hT p e he κ b c l).2.2).1 h6 l le_rfl]
    exact (((hmem c).1 hc) l).1)
  exact ⟨ρ, h1, h2, fun c hc => h4 c ((hmem c).2 hc)⟩

end TeichmullerSeries
end Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
