import LargeCharacteristic.Descent.GenericSpreadParts
import LargeCharacteristic.Excellent.Defs
import LargeCharacteristic.Excellent.UnmixedAux

noncomputable section

namespace LargeCharacteristic.Excellent

namespace Descent

open LargeCharacteristic.Descent LargeCharacteristic.Descent.GenericData

open IsLocalRing

section LocalLift

variable {O : Type*} [CommRing O]

private lemma genericSpread_ncard_range_le {α : Type*} {n : ℕ} (v : Fin n → α) :
    (Set.range v).ncard ≤ n := by
  rw [← Set.image_univ]
  exact (Set.ncard_image_le (Set.finite_univ)).trans (by simp [Set.ncard_univ])

theorem genericSpread_height_centre [IsDomain O] [IsLocalRing O]
    [IsNoetherianRing O] (hO : IsExcellentRing O) {μ : ℕ} {I : ℝ → Ideal O}
    {c : Ideal O} [c.IsPrime] {m e f : ℕ} {x : Fin m → O} {Y : Fin e → O} {u : Fin f → O}
    {w : Fin e → ℚ} (hL : IsInvariantLift μ I c x Y u w) :
    c.height = e ∧ IsRegularLocalRing (O ⧸ c) := by
  classical
  obtain ⟨-, hm, -, hdim, -, hc, hrel⟩ := hL
  have hrad := genericSpread_span_le_radical x Y (fun j => (w j : ℝ)) hrel
  rw [← hc] at hrad
  have hYc : Ideal.span (Set.range Y) ≤ c := by
    rw [hc]; exact Ideal.span_mono Set.subset_union_right
  have hmin : c ∈ (Ideal.span (Set.range Y)).minimalPrimes :=
    ⟨⟨inferInstance, hYc⟩, fun p ⟨hp, hYp⟩ _ => hrad.trans (hp.radical_le_iff.mpr hYp)⟩
  have hht : c.height ≤ e :=
    (Ideal.height_le_card_of_mem_minimalPrimes_span (Set.finite_range Y) hmin).trans
      (by exact_mod_cast genericSpread_ncard_range_le Y)
  have : Nontrivial (O ⧸ c) :=
    Ideal.Quotient.nontrivial_iff.mpr (Ideal.IsPrime.ne_top inferInstance)
  have : IsLocalRing (O ⧸ c) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk c) Ideal.Quotient.mk_surjective
  have : IsLocalHom (Ideal.Quotient.mk c) :=
    Function.Surjective.isLocalHom _ Ideal.Quotient.mk_surjective
  have hmem : ∀ z : O, Ideal.Quotient.mk c z ∈ maximalIdeal (O ⧸ c) ↔ z ∈ maximalIdeal O := by
    intro z
    rw [mem_maximalIdeal, mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff,
      isUnit_map_iff (Ideal.Quotient.mk c)]
  have hmax : maximalIdeal (O ⧸ c) =
      Ideal.span (Set.range fun i => Ideal.Quotient.mk c (u i)) := by
    apply le_antisymm
    · intro z hz
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
      have hz' : z ∈ maximalIdeal O := (hmem z).mp hz
      rw [← hm] at hz'
      have h1 := Ideal.mem_map_of_mem (Ideal.Quotient.mk c) hz'
      rw [Ideal.map_span] at h1
      refine (Ideal.span_le.mpr ?_) h1
      rintro _ ⟨y, hy, rfl⟩
      rcases hy with (hy | hy) | ⟨i, rfl⟩
      · have : y ∈ c := by rw [hc]; exact Ideal.subset_span (Or.inl hy)
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr this]; exact Ideal.zero_mem _
      · have : y ∈ c := by rw [hc]; exact Ideal.subset_span (Or.inr hy)
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr this]; exact Ideal.zero_mem _
      · exact Ideal.subset_span ⟨i, rfl⟩
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      refine (hmem (u i)).mpr ?_
      rw [← hm]
      exact Ideal.subset_span (Or.inr ⟨i, rfl⟩)
  have hsf : Submodule.spanFinrank (maximalIdeal (O ⧸ c)) ≤ f := by
    rw [hmax]
    exact (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range _)).trans
      (genericSpread_ncard_range_le _)
  have hmaxc : (maximalIdeal O).map (Ideal.Quotient.mk c) = maximalIdeal (O ⧸ c) :=
    map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  have hcat : IsCatenaryRing O := hO.2.2.2 O
  have hsum := unmixedAux_height_le_of_isCatenary hcat c (maximalIdeal O)
    (le_maximalIdeal (Ideal.IsPrime.ne_top inferInstance))
  rw [hmaxc] at hsum
  have hdimO : (maximalIdeal O).height = ((e + f : ℕ) : ℕ∞) := by
    have h1 : ((maximalIdeal O).height : WithBot ℕ∞) = ((e + f : ℕ) : WithBot ℕ∞) := by
      rw [maximalIdeal_height_eq_ringKrullDim, hdim]
    exact_mod_cast h1
  have hmf : (maximalIdeal (O ⧸ c)).height ≤ f := by
    have := Ideal.height_le_spanFinrank (maximalIdeal (O ⧸ c)) (Ideal.IsPrime.ne_top inferInstance)
    exact this.trans (by exact_mod_cast hsf)
  rw [hdimO] at hsum
  obtain ⟨a, ha⟩ : ∃ a : ℕ, c.height = a :=
    ⟨(c.height).toNat, (ENat.natCast_toNat (ne_top_of_le_ne_top (ENat.natCast_ne_top e) hht)).symm⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, (maximalIdeal (O ⧸ c)).height = b :=
    ⟨((maximalIdeal (O ⧸ c)).height).toNat,
      (ENat.natCast_toNat (ne_top_of_le_ne_top (ENat.natCast_ne_top f) hmf)).symm⟩
  rw [ha, hb] at hsum
  rw [ha] at hht
  rw [hb] at hmf
  have n1 : e + f ≤ a + b := by exact_mod_cast hsum
  have n2 : b ≤ f := by exact_mod_cast hmf
  have n3 : a ≤ e := by exact_mod_cast hht
  refine ⟨by rw [ha]; congr 1; omega, ?_⟩
  refine IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ ?_
  rw [← maximalIdeal_height_eq_ringKrullDim, hb]
  have : b = f := by omega
  rw [this]
  exact_mod_cast hsf

end LocalLift

section Spread

variable {B : Type*} [CommRing B] (q : Ideal B) [q.IsPrime]

end Spread

section Spread2

variable {B : Type*} [CommRing B] (q : Ideal B) [q.IsPrime]

end Spread2

section PBasisSpread

universe u

variable {p : ℕ} [Fact p.Prime] {B : Type u} [CommRing B] [IsNoetherianRing B]

end PBasisSpread

section CommonDenominator

end CommonDenominator

end Descent

end LargeCharacteristic.Excellent

end
