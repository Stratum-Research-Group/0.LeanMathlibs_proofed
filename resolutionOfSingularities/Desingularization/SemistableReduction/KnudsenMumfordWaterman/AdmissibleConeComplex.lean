import Mathlib
import Desingularization.SemistableReduction.StrictSemistability.KnudsenMumfordWaterman
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.ConeComplexes
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.RationalExtension
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.FiniteCone
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.MinimalFace
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.FaceImages
namespace Desingularization.SemistableReduction.RationalConeComplexes

open Desingularization.SemistableReduction.KnudsenMumfordWaterman

section

variable {n : ℕ} {r : Fin n → ℕ} {V : (i : Fin n) → Finset (Fin (r i) → ℤ)}
  {ℓ : (i : Fin n) → (Fin (r i) → ℤ) →+ ℤ} {le : Fin n → Fin n → Prop}
  {g : (j i : Fin n) → (Fin (r j) → ℤ) →+ (Fin (r i) → ℤ)}

theorem exists_cell_isMinimalFace_preimage (hC : IsConicalPolyhedralComplex n r V ℓ le g) (i : Fin n) (p : RatVec (r i)) :
    ∃ x : (Σ j, RatVec (r j)), (p ∈ finiteCone ((V i).image toRatVec) ∧ p ≠ 0) →
      le x.1 i ∧ IsMinimalFace (V i) p ((V x.1).image (g x.1 i)) ∧ x.2 ∈ finiteCone ((V x.1).image toRatVec) ∧
        ratExtendMap (g x.1 i) x.2 = p := by
  by_cases hp : p ∈ finiteCone ((V i).image toRatVec) ∧ p ≠ 0
  · obtain ⟨F, hF⟩ := exists_isMinimalFace (V i) hp.1
    obtain ⟨j, hji, hjF⟩ := hC.2.2.2.2.2.1 i F (hF.nonempty_of_ne_zero hp.2) hF.1
    have hpc := hF.2.1
    rw [← hjF, ← image_finiteCone_eq_finiteCone_image hC hji] at hpc
    obtain ⟨q, hq, hqp⟩ := hpc
    exact ⟨⟨j, q⟩, fun _ => ⟨hji, hjF ▸ hF, hq, hqp⟩⟩
  · exact ⟨⟨i, p⟩, fun h => absurd h hp⟩

end

theorem isAdmissibleOfIsConeComplex_of_farkasLemma (_hF : FarkasLemma) : IsAdmissibleOfIsConeComplex := by
  classical
  intro n r V ℓ le g hC
  choose hm hhm using exists_cell_isMinimalFace_preimage hC
  have hcone : ∀ k i, le k i → ∀ q ∈ finiteCone ((V k).image toRatVec),
      ratExtendMap (g k i) q ∈ finiteCone ((V i).image toRatVec) := by
    intro k i h q hq
    have : ratExtendMap (g k i) q ∈ ratExtendMap (g k i) '' finiteCone ((V k).image toRatVec) := ⟨q, hq, rfl⟩
    rw [image_finiteCone_eq_finiteCone_image hC h] at this
    exact finiteCone_mono (Finset.image_subset_image (image_generators_subset_of_le hC h)) this
  have hh : ∀ i (p : RatVec (r i)), p ∈ finiteCone ((V i).image toRatVec) → p ≠ 0 →
      ratExtendForm (ℓ i) p = ratExtendForm (ℓ (hm i p).1) (hm i p).2 := by
    intro i p hp hp0
    obtain ⟨h1, _, h3, h4⟩ := hhm i p ⟨hp, hp0⟩
    conv_lhs => rw [← h4]
    exact ratExtendForm_ratExtendMap_of_le hC h1 _ (finiteCone_subset_ratSpan _ h3)
  refine
    { pos := ?_, vint := ?_, lint := ?_, gint := ?_, inj := ?_, hl := ?_, comp := ?_, fn := ?_,
      isIntegralOfIntegralTransition := ?_, vface := ?_, home := ?_ }
  · intro i w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
    show 0 < ratExtendForm (ℓ i) (toRatVec v)
    rw [ratExtendForm_toRatVec]; exact_mod_cast hC.1 i v hv
  · intro i w hw
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.1 hw
    exact isIntegral_toRatVec v
  · intro i p hp; exact exists_ratExtendForm_eq_intCast_of_isIntegral _ p hp
  · intro j i _ p hp; exact isIntegral_ratExtendMap _ p hp
  · intro j i h; exact ratExtendMap_injective _ (hC.2.1 j i h)
  · intro j i h; exact ratExtendForm_ratExtendMap_of_le hC h
  · intro k j i hkj hji
    exact ⟨(hC.2.2.2.2.2.2.2 k j i hkj hji).1, ratExtendMap_comp_of_le hC hkj hji⟩
  · intro j i h; exact exists_linearForm_nonneg_eq_zero_iff_mem_image hC h
  · intro j i h q _ hq; exact isIntegral_of_isIntegral_ratExtendMap hC h q hq
  · intro j i h w; exact mem_image_generators_iff hC h w
  · refine ⟨Σ j, RatVec (r j), hm, ?_, ?_, ?_⟩
    · intro i p hp p' hp' e
      have a := (hhm i p ⟨hp.2.1, hp.2.2⟩).2.2.2
      have b := (hhm i p' ⟨hp'.2.1, hp'.2.2⟩).2.2.2
      calc p = ratExtendMap (g (hm i p).1 i) (hm i p).2 := a.symm
        _ = ratExtendMap (g (hm i p').1 i) (hm i p').2 := by rw [e]
        _ = p' := b
    · intro k i hki q hq
      have hq' : q ∈ finiteCone ((V k).image toRatVec) ∧ q ≠ 0 := ⟨hq.2.1, hq.2.2⟩
      have hp' : ratExtendMap (g k i) q ∈ finiteCone ((V i).image toRatVec) ∧ ratExtendMap (g k i) q ≠ 0 := by
        refine ⟨hcone k i hki q hq'.1, fun h0 => hq'.2 ?_⟩
        exact ratExtendMap_injective _ (hC.2.1 k i hki) (h0.trans (map_zero _).symm)
      have hx := hhm k q hq'
      have hy := hhm i (ratExtendMap (g k i) q) hp'
      revert hx hy
      show ∀ _ _, hm i (ratExtendMap (g k i) q) = hm k q
      generalize hm k q = x
      generalize hm i (ratExtendMap (g k i) q) = y
      rintro ⟨hxk, hxF, hx2, hxq⟩ ⟨hyi, hyF, hy2, hyp⟩
      obtain ⟨j, q0⟩ := x
      obtain ⟨j', p0⟩ := y
      dsimp only at hxk hxF hx2 hxq hyi hyF hy2 hyp
      have hmap := isMinimalFace_image_of_isMinimalFace hC hki hxF (hxF.nonempty_of_ne_zero hq'.2)
      obtain ⟨hji, hc⟩ := hC.2.2.2.2.2.2.2 j k i hxk hki
      have himg : ((V j).image (g j k)).image (g k i) = (V j).image (g j i) := by
        rw [Finset.image_image]
        exact Finset.image_congr fun v hv => (hc v hv).symm
      rw [himg] at hmap
      have e := hyF.unique hmap
      obtain rfl : j' = j := hC.2.2.2.2.2.2.1 j' j i hyi hji e
      have : p0 = q0 := by
        apply ratExtendMap_injective _ (hC.2.1 j' i hyi)
        rw [hyp, ← hxq, ratExtendMap_comp_of_le hC hxk hki _ (finiteCone_subset_ratSpan _ hx2)]
      rw [this]
    · intro i i' p hp p' hp' e
      show ratExtendForm (ℓ i) p = ratExtendForm (ℓ i') p'
      rw [hh i p hp.2.1 hp.2.2, hh i' p' hp'.2.1 hp'.2.2, e]

end Desingularization.SemistableReduction.RationalConeComplexes
