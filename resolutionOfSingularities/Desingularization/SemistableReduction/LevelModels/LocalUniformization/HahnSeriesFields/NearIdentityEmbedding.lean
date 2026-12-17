import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.LeadingTermRoots

open Polynomial

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords

namespace LeadingTerms

variable {F : Type*} [NormedField F] [IsUltrametricDist F]

def IsLeadingTermGraph (G : Subring (F × F)) : Prop := ∀ z ∈ G, SameLeadingTerm z.1 z.2

lemma exists_maximal_isLeadingTermGraph_ge (G₀ : Subring (F × F)) (h : IsLeadingTermGraph G₀) : ∃ G, G₀ ≤ G ∧ Maximal IsLeadingTermGraph G := by
  refine zorn_le_nonempty₀ {G | IsLeadingTermGraph G} (fun c hc hch G hG => ⟨sSup c, fun z hz => ?_,
    fun G hG => le_sSup hG⟩) G₀ h
  obtain ⟨H, hH, hz⟩ := (Subring.mem_sSup_of_directedOn ⟨G, hG⟩ hch.directedOn).mp hz
  exact hc hH z hz

lemma mem_of_maximal_of_sameLeadingTerm_eval₂ {G : Subring (F × F)} (hG : Maximal IsLeadingTermGraph G) (b y : F)
    (h : ∀ p : G[X], SameLeadingTerm (p.eval₂ ((RingHom.fst F F).comp G.subtype) b)
      (p.eval₂ ((RingHom.snd F F).comp G.subtype) y)) : (b, y) ∈ G := by
  have h1 : IsLeadingTermGraph (eval₂RingHom G.subtype (b, y)).range := by
    rintro _ ⟨p, rfl⟩
    have e1 := hom_eval₂ p G.subtype (RingHom.fst F F) (b, y)
    have e2 := hom_eval₂ p G.subtype (RingHom.snd F F) (b, y)
    have := h p
    simp only [RingHom.coe_fst, RingHom.coe_snd] at e1 e2
    rw [← e1, ← e2] at this
    exact this
  have h2 : G ≤ (eval₂RingHom G.subtype (b, y)).range := fun z hz => ⟨C ⟨z, hz⟩, by simp⟩
  exact hG.le_of_ge h1 h2 ⟨X, by simp⟩

def fractionSubring (G : Subring (F × F)) : Subring (F × F) where
  carrier := {z | ∃ s ∈ G, s.1 ≠ 0 ∧ z * s ∈ G}
  mul_mem' := by
    rintro a b ⟨s, hs, h1, h2⟩ ⟨t, ht, h3, h4⟩
    exact ⟨s * t, mul_mem hs ht, mul_ne_zero h1 h3, by
      rw [mul_mul_mul_comm]; exact mul_mem h2 h4⟩
  one_mem' := ⟨1, one_mem _, one_ne_zero, by simpa using one_mem G⟩
  add_mem' := by
    rintro a b ⟨s, hs, h1, h2⟩ ⟨t, ht, h3, h4⟩
    refine ⟨s * t, mul_mem hs ht, mul_ne_zero h1 h3, ?_⟩
    have : (a + b) * (s * t) = a * s * t + b * t * s := by ring
    rw [this]
    exact add_mem (mul_mem h2 ht) (mul_mem h4 hs)
  zero_mem' := ⟨1, one_mem _, one_ne_zero, by simpa using zero_mem G⟩
  neg_mem' := by
    rintro a ⟨s, hs, h1, h2⟩
    exact ⟨s, hs, h1, by rw [neg_mul]; exact neg_mem h2⟩

lemma ne_zero_of_sameLeadingTerm {x y : F} (h : SameLeadingTerm x y) (hx : x ≠ 0) : y ≠ 0 := by
  rw [← norm_ne_zero_iff, h.norm_eq, norm_ne_zero_iff]; exact hx

lemma isField_of_maximal {G : Subring (F × F)} (hG : Maximal IsLeadingTermGraph G) : IsField G := by
  have h1 : IsLeadingTermGraph (fractionSubring G) := by
    rintro z ⟨s, hs, h1, h2⟩
    have h3 := hG.prop s hs
    have := (hG.prop _ h2).mul h3.inv
    simpa [mul_inv_cancel_right₀ h1, mul_inv_cancel_right₀ (ne_zero_of_sameLeadingTerm h3 h1)] using this
  have h2 : G ≤ fractionSubring G := fun z hz => ⟨1, one_mem _, one_ne_zero, by simpa using hz⟩
  refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, ?_⟩
  rintro ⟨a, ha⟩ h0
  have h3 := hG.prop a ha
  have h4 : a.1 ≠ 0 := by
    intro h
    apply h0
    have := h3.norm_eq
    rw [h, norm_zero, norm_eq_zero] at this
    exact Subtype.ext (Prod.ext h this)
  have h5 : a * (a.1⁻¹, a.2⁻¹) = 1 :=
    Prod.ext (mul_inv_cancel₀ h4) (mul_inv_cancel₀ (ne_zero_of_sameLeadingTerm h3 h4))
  exact ⟨⟨(a.1⁻¹, a.2⁻¹), hG.le_of_ge h1 h2 ⟨a, ha, h4, by
    rw [mul_comm, h5]; exact one_mem G⟩⟩, Subtype.ext h5⟩

end LeadingTerms

open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.LeadingTerms

universe u

theorem extendsNearIdentityEmbedding : ExtendsNearIdentityEmbedding.{u} := by
  intro F _ _ _ hS L σ hσ
  obtain ⟨G, hle, hG⟩ := exists_maximal_isLeadingTermGraph_ge (L.subtype.prod σ).range (by
    rintro _ ⟨x, rfl⟩
    by_cases hx : x = 0
    · left; simp [hx]
    · exact Or.inr (hσ x hx))
  letI : Field G := (isField_of_maximal hG).toField
  let φ : G →+* F := (RingHom.fst F F).comp G.subtype
  let ψ : G →+* F := (RingHom.snd F F).comp G.subtype
  have hP : ∀ x, SameLeadingTerm (φ x) (ψ x) := fun x => hG.prop x.1 x.2
  have h1 : Function.Surjective φ :=
    surjective_of_sphericallyComplete φ ψ hS hP fun b y h => ⟨⟨_, mem_of_maximal_of_sameLeadingTerm_eval₂ hG b y h⟩, rfl⟩
  have h2 : Function.Surjective ψ :=
    surjective_of_sphericallyComplete ψ φ hS (fun x => (hP x).symm) fun b y h =>
      ⟨⟨_, mem_of_maximal_of_sameLeadingTerm_eval₂ hG y b fun p => (h p).symm⟩, rfl⟩
  let e₁ := RingEquiv.ofBijective φ ⟨φ.injective, h1⟩
  let e₂ := RingEquiv.ofBijective ψ ⟨ψ.injective, h2⟩
  have key : ∀ x, (e₁.symm.trans e₂) (φ x) = ψ x := fun x => by
    change e₂ (e₁.symm (e₁ x)) = _
    rw [e₁.symm_apply_apply]; rfl
  refine ⟨e₁.symm.trans e₂, fun x hx => ?_, fun x => key ⟨_, hle ⟨x, rfl⟩⟩⟩
  obtain ⟨z, rfl⟩ := h1 x
  rw [key]
  exact (hP z).norm_sub_lt hx

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
