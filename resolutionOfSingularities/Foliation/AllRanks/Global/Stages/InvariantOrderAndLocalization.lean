import Foliation.AllRanks.Global.Stages.StageDatumRestriction
import Foliation.AllRanks.Resolution.InvariantChartTheoremsAnyUniverse

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe v

namespace Foliation.AllRanks.Global.Stages

open Resolution

def invToLex (v : List ℚ) : List (WithTop ℚ) := v.map ((↑) : ℚ → WithTop ℚ) ++ [⊤]

theorem invToLex_injective : Function.Injective invToLex := by
  intro v w h
  unfold invToLex at h
  have h2 := List.append_inj_left' h rfl
  exact List.map_injective_iff.mpr WithTop.coe_injective h2

theorem invariantLexLt_iff_invToLex_lt (v w : List ℚ) : InvariantLexLt v w ↔ invToLex v < invToLex w := Iff.rfl

theorem invariantLexLt_trans_of_invariantLexLt {u v w : List ℚ} (h1 : InvariantLexLt u v) (h2 : InvariantLexLt v w) : InvariantLexLt u w := by
  rw [invariantLexLt_iff_invToLex_lt] at *; exact lt_trans h1 h2

theorem invariantLexLt_of_invariantLexLe_of_invariantLexLt {u v w : List ℚ} (h1 : InvariantLexLe u v) (h2 : InvariantLexLt v w) : InvariantLexLt u w := by
  rcases h1 with rfl | h1
  · exact h2
  · exact invariantLexLt_trans_of_invariantLexLt h1 h2

theorem invariantLexLt_trichotomy (v w : List ℚ) : InvariantLexLt v w ∨ v = w ∨ InvariantLexLt w v := by
  rcases lt_trichotomy (invToLex v) (invToLex w) with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (invToLex_injective h))
  · exact Or.inr (Or.inr h)

variable {M : Type v} [CommRing M]

def toDualNumber {L : Type v} [CommRing L] (ι : M →+* L) (D : IntDerivation M) : M →+* DualNumber L where
  toFun f := TrivSqZeroExt.inl (ι f) + TrivSqZeroExt.inr (ι (D f))
  map_one' := by ext <;> simp
  map_mul' a b := by
    ext
    · simp
    · simp; ring
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp

lemma toDualNumber_fst {L : Type v} [CommRing L] (ι : M →+* L) (D : IntDerivation M) (f : M) :
    (toDualNumber ι D f).fst = ι f := by simp [toDualNumber]

lemma toDualNumber_snd {L : Type v} [CommRing L] (ι : M →+* L) (D : IntDerivation M) (f : M) :
    (toDualNumber ι D f).snd = ι (D f) := by simp [toDualNumber]

theorem exists_derivation_localization (h : M) (D : IntDerivation M) : ∃ D' : IntDerivation (Localization.Away h),
    ∀ f, D' (algebraMap M _ f) = algebraMap M _ (D f) := by
  have hu : IsUnit (toDualNumber (algebraMap M (Localization.Away h)) D h) := by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, toDualNumber_fst]
    exact IsLocalization.Away.algebraMap_isUnit h
  let lift : Localization.Away h →+* DualNumber (Localization.Away h) := IsLocalization.Away.lift h hu
  have hlift : ∀ f, lift (algebraMap M _ f) = toDualNumber (algebraMap M (Localization.Away h)) D f := by
    intro f
    exact IsLocalization.lift_eq _ f
  have hfst : ∀ a, (lift a).fst = a := by
    have : (TrivSqZeroExt.fstHom (Localization.Away h) (Localization.Away h) (Localization.Away h)).toRingHom.comp lift =
        RingHom.id _ := by
      apply IsLocalization.ringHom_ext (Submonoid.powers h)
      ext f
      simp only [RingHom.comp_apply, RingHom.id_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
      rw [hlift]
      exact toDualNumber_fst _ D f
    intro a
    exact congrArg (fun g : Localization.Away h →+* Localization.Away h => g a) this
  refine ⟨Presentation.derivationOfLeibniz (fun a => (lift a).snd) (fun a b => by simp) (fun a b => ?_), fun f => ?_⟩
  · show (lift (a * b)).snd = a * (lift b).snd + b * (lift a).snd
    rw [map_mul, TrivSqZeroExt.snd_mul, hfst, hfst, op_smul_eq_mul]
    simp only [smul_eq_mul]
    ring
  · show (lift (algebraMap M _ f)).snd = _
    rw [hlift, toDualNumber_snd]

theorem exists_datum_localization (Δ : DerivationDatum M) (hD : Δ.IsLieDatum) (h : M) :
    ∃ Dh : Fin Δ.rank → IntDerivation (Localization.Away h), Δ.CompatibleDerivations (algebraMap M _) Dh ∧
      (Δ.baseChange (algebraMap M _) Dh).IsLieDatum := by
  choose Dh hDh using fun i => exists_derivation_localization h (Δ.derivation i)
  have hc : Δ.CompatibleDerivations (algebraMap M (Localization.Away h)) Dh := fun i f => hDh i f
  refine ⟨Dh, hc, StageRestriction.isLieDatum_baseChange _ (fun E hE y => StageRestriction.derivation_localization_eq_zero (Submonoid.powers h) E hE y) ?_ Δ hD Dh hc⟩
  have := hD.1
  exact IsLocalization.isNoetherianRing (Submonoid.powers h) _ inferInstance

theorem lowInv_nhd_or_inv_eq (Δ : DerivationDatum M) (hD : Δ.IsLieDatum) (q : Ideal M) (hq : q.IsPrime) (v : List ℚ)
    (hnot : ¬ (Δ.ideal ≤ q ∧ InvariantLexLt v (Δ.invariantAt q))) :
    (∃ h ∉ q, ∀ P : Ideal M, P.IsPrime → Δ.ideal ≤ P → h ∉ P → InvariantLexLt (Δ.invariantAt P) v) ∨
      (Δ.ideal ≤ q ∧ Δ.invariantAt q = v) := by
  by_cases hR : Δ.ideal ≤ q
  · rcases invariantLexLt_trichotomy (Δ.invariantAt q) v with hlt | heq | hgt
    · left
      obtain ⟨xs, hxs, -⟩ := (AnyUniverse.contactsLeRankAndRunExists Δ q hD hq hR).2
      obtain ⟨h, hh, hP⟩ := (AnyUniverse.invariantUpperSemicontinuous Δ hD).2.2 q hq hR xs hxs
      exact ⟨h, hh, fun P hPp hRP hhP => invariantLexLt_of_invariantLexLe_of_invariantLexLt (hP P hPp hRP hhP).1 hlt⟩
    · exact Or.inr ⟨hR, heq⟩
    · exact absurd ⟨hR, hgt⟩ hnot
  · left
    obtain ⟨g, hg, hgq⟩ := SetLike.not_le_iff_exists.mp hR
    exact ⟨g, hgq, fun P _ hRP hgP => absurd (hRP hg) hgP⟩

end Foliation.AllRanks.Global.Stages

end
