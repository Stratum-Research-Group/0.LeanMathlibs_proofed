import Desingularization.SemistableReduction.TaylorPolydiscs.UniversalPolydiscFiber
import Desingularization.HahnEmbedding.HahnSeriesAlgClosed
open Polynomial

namespace Desingularization.SemistableReduction.UniversalPolydiscs.MaximalIsometricGraphs

variable {E₁ E₂ : Type*} [NormedField E₁] [NormedField E₂]

def IsIsometricGraph (A : Subfield E₁) (G : Subring (E₁ × E₂)) : Prop := ∀ z ∈ G, ‖z.1‖ = ‖z.2‖ ∧ z.1 ∈ A

lemma exists_le_maximal_isIsometricGraph (A : Subfield E₁) (G₀ : Subring (E₁ × E₂)) (h : IsIsometricGraph A G₀) :
    ∃ G, G₀ ≤ G ∧ Maximal (IsIsometricGraph A) G := by
  refine zorn_le_nonempty₀ {G | IsIsometricGraph A G} (fun c hc hch G hG => ⟨sSup c, fun z hz => ?_,
    fun G hG => le_sSup hG⟩) G₀ h
  obtain ⟨H, hH, hz⟩ := (Subring.mem_sSup_of_directedOn ⟨G, hG⟩ hch.directedOn).mp hz
  exact hc hH z hz

def graphFst (G : Subring (E₁ × E₂)) : G →+* E₁ := (RingHom.fst E₁ E₂).comp G.subtype
def graphSnd (G : Subring (E₁ × E₂)) : G →+* E₂ := (RingHom.snd E₁ E₂).comp G.subtype

lemma mem_of_maximal_of_norm_eval₂_eq {A : Subfield E₁} {G : Subring (E₁ × E₂)} (hG : Maximal (IsIsometricGraph A) G) (b : E₁) (y : E₂)
    (hb : b ∈ A) (h : ∀ p : G[X], ‖p.eval₂ (graphFst G) b‖ = ‖p.eval₂ (graphSnd G) y‖) : (b, y) ∈ G := by
  have h1 : IsIsometricGraph A (eval₂RingHom G.subtype (b, y)).range := by
    rintro _ ⟨p, rfl⟩
    have e1 := hom_eval₂ p G.subtype (RingHom.fst E₁ E₂) (b, y)
    have e2 := hom_eval₂ p G.subtype (RingHom.snd E₁ E₂) (b, y)
    simp only [RingHom.coe_fst, RingHom.coe_snd] at e1 e2
    change ‖(eval₂ G.subtype (b, y) p).1‖ = ‖(eval₂ G.subtype (b, y) p).2‖ ∧
      (eval₂ G.subtype (b, y) p).1 ∈ A
    rw [e1, e2]
    refine ⟨h p, ?_⟩
    · change p.eval₂ (graphFst G) b ∈ A
      rw [eval₂_eq_sum_range]
      refine Subfield.sum_mem _ fun i _ => Subfield.mul_mem _ ?_ (Subfield.pow_mem _ hb _)
      exact (hG.prop _ (p.coeff i).2).2
  have h2 : G ≤ (eval₂RingHom G.subtype (b, y)).range := fun z hz => ⟨C ⟨z, hz⟩, by simp⟩
  exact hG.le_of_ge h1 h2 ⟨X, by simp⟩

def graphFractions (G : Subring (E₁ × E₂)) : Subring (E₁ × E₂) where
  carrier := {z | ∃ s ∈ G, s.1 ≠ 0 ∧ s.2 ≠ 0 ∧ z * s ∈ G}
  mul_mem' := by
    rintro a b ⟨s, hs, h1, h1', h2⟩ ⟨t, ht, h3, h3', h4⟩
    exact ⟨s * t, mul_mem hs ht, mul_ne_zero h1 h3, mul_ne_zero h1' h3', by
      rw [mul_mul_mul_comm]; exact mul_mem h2 h4⟩
  one_mem' := ⟨1, one_mem _, one_ne_zero, one_ne_zero, by simpa using one_mem G⟩
  add_mem' := by
    rintro a b ⟨s, hs, h1, h1', h2⟩ ⟨t, ht, h3, h3', h4⟩
    refine ⟨s * t, mul_mem hs ht, mul_ne_zero h1 h3, mul_ne_zero h1' h3', ?_⟩
    have : (a + b) * (s * t) = a * s * t + b * t * s := by ring
    rw [this]
    exact add_mem (mul_mem h2 ht) (mul_mem h4 hs)
  zero_mem' := ⟨1, one_mem _, one_ne_zero, one_ne_zero, by simpa using zero_mem G⟩
  neg_mem' := by
    rintro a ⟨s, hs, h1, h1', h2⟩
    exact ⟨s, hs, h1, h1', by rw [neg_mul]; exact neg_mem h2⟩

lemma snd_ne_zero_of_fst_ne_zero {A : Subfield E₁} {G : Subring (E₁ × E₂)} (hG : IsIsometricGraph A G) {z : E₁ × E₂} (hz : z ∈ G)
    (h : z.1 ≠ 0) : z.2 ≠ 0 := by
  rw [← norm_ne_zero_iff, ← (hG z hz).1, norm_ne_zero_iff]; exact h

lemma isField_of_maximal {A : Subfield E₁} {G : Subring (E₁ × E₂)} (hG : Maximal (IsIsometricGraph A) G) : IsField G := by
  have h1 : IsIsometricGraph A (graphFractions G) := by
    rintro z ⟨s, hs, h1, h1', h2⟩
    have h3 := hG.prop s hs
    have h4 := hG.prop _ h2
    have e1 : z.1 = (z * s).1 * s.1⁻¹ := by simp [mul_inv_cancel_right₀ h1]
    have e2 : z.2 = (z * s).2 * s.2⁻¹ := by simp [mul_inv_cancel_right₀ h1']
    refine ⟨?_, ?_⟩
    · rw [e1, e2, norm_mul, norm_mul, norm_inv, norm_inv, h4.1, h3.1]
    · rw [e1]; exact Subfield.mul_mem _ h4.2 (Subfield.inv_mem _ h3.2)
  have h2 : G ≤ graphFractions G := fun z hz => ⟨1, one_mem _, one_ne_zero, one_ne_zero, by simpa using hz⟩
  refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, ?_⟩
  rintro ⟨a, ha⟩ h0
  have h3 := hG.prop a ha
  have h4 : a.1 ≠ 0 := by
    intro h
    apply h0
    have := h3.1
    rw [h, norm_zero, eq_comm, norm_eq_zero] at this
    exact Subtype.ext (Prod.ext h this)
  have h4' := snd_ne_zero_of_fst_ne_zero hG.prop ha h4
  have h5 : a * (a.1⁻¹, a.2⁻¹) = 1 := Prod.ext (mul_inv_cancel₀ h4) (mul_inv_cancel₀ h4')
  exact ⟨⟨(a.1⁻¹, a.2⁻¹), hG.le_of_ge h1 h2 ⟨a, ha, h4, h4', by
    rw [mul_comm, h5]; exact one_mem G⟩⟩, Subtype.ext h5⟩

lemma graphFst_injective {A : Subfield E₁} {G : Subring (E₁ × E₂)} (hG : IsIsometricGraph A G) :
    Function.Injective (graphFst G) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨z, hz⟩ h
  have h2 := (hG z hz).1
  change z.1 = 0 at h
  rw [h, norm_zero, eq_comm, norm_eq_zero] at h2
  exact Subtype.ext (Prod.ext h h2)

lemma graphSnd_injective {A : Subfield E₁} {G : Subring (E₁ × E₂)} (hG : IsIsometricGraph A G) :
    Function.Injective (graphSnd G) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨z, hz⟩ h
  have h2 := (hG z hz).1
  change z.2 = 0 at h
  rw [h, norm_zero, norm_eq_zero] at h2
  exact Subtype.ext (Prod.ext h2 h)

end Desingularization.SemistableReduction.UniversalPolydiscs.MaximalIsometricGraphs
