import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.DivisorResolutionPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.PrincipalTransformExistence
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.PrincipalTransformUniqueness
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.AdmissibleSequenceCartier
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.AdmissibleSequenceSmooth
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.BoundarySupportTransform
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.LocallyPrincipalBlowup.StrictLogResolution

open Classical

namespace ProductFactorizationOffExceptional

theorem exists_eq_span_singleton_mul_of_le {R : Type u} [CommRing R] (e : R) (I : Ideal R) (h : I ≤ Ideal.span {e}) :
    ∃ J : Ideal R, I = Ideal.span {e} * J := by
  refine ⟨I.colon {e}, le_antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 (h hx)
    refine Ideal.mem_span_singleton_mul.2 ⟨y, Submodule.mem_colon_singleton.2 ?_, mul_comm _ _⟩
    rwa [smul_eq_mul]
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Ideal.mem_span_singleton_mul.1 hx
    have := Submodule.mem_colon_singleton.1 hy
    rwa [smul_eq_mul, mul_comm] at this

theorem mul_dvd_of_map_eq_span_mul {R R' : Type u} [CommRing R] [CommRing R'] (φ : R →+* R') (a b h c : Ideal R) (a' b' h' : Ideal R')
    (hc : c = ⊤ ∨ c.IsPrime) (e : R') (he : e ∈ nonZeroDivisors R') (hE : c.map φ = Ideal.span {e}) (hd : a * b ∣ h)
    (ha : a.map φ = (if a ≤ c then c.map φ else ⊤) * a') (hb : b.map φ = (if b ≤ c then c.map φ else ⊤) * b')
    (hh : h.map φ = (if h ≤ c then c.map φ else ⊤) * h') : a' * b' ∣ h' := by
  obtain ⟨g, rfl⟩ := hd
  rw [Ideal.map_mul, Ideal.map_mul] at hh
  by_cases hle : a * b * g ≤ c
  · rw [if_pos hle, hE] at hh
    by_cases h1 : a ≤ c
    · rw [if_pos h1, hE] at ha
      generalize (if b ≤ c then c.map φ else ⊤) = εb at hb
      rw [ha, hb] at hh
      have h2 : a' * b' * (εb * g.map φ) = h' := PrincipalTransformUniqueness.eq_of_span_singleton_mul_eq he (by rw [← hh]; ring)
      exact ⟨_, h2.symm⟩
    by_cases h2 : b ≤ c
    · rw [if_pos h2, hE] at hb
      generalize (if a ≤ c then c.map φ else ⊤) = εa at ha
      rw [ha, hb] at hh
      have h2 : a' * b' * (εa * g.map φ) = h' := PrincipalTransformUniqueness.eq_of_span_singleton_mul_eq he (by rw [← hh]; ring)
      exact ⟨_, h2.symm⟩
    have hP : c.IsPrime := hc.resolve_left fun h0 => h1 (h0 ▸ le_top)
    have h3 : g ≤ c := by
      rcases (Ideal.IsPrime.mul_le hP).1 hle with h4 | h4
      · exact absurd ((Ideal.IsPrime.mul_le hP).1 h4) (not_or.2 ⟨h1, h2⟩)
      · exact h4
    obtain ⟨g', hg'⟩ := exists_eq_span_singleton_mul_of_le e (g.map φ) (hE ▸ Ideal.map_mono h3)
    rw [if_neg h1, Ideal.top_mul] at ha
    rw [if_neg h2, Ideal.top_mul] at hb
    rw [ha, hb, hg'] at hh
    have h5 : a' * b' * g' = h' := PrincipalTransformUniqueness.eq_of_span_singleton_mul_eq he (by rw [← hh]; ring)
    exact ⟨_, h5.symm⟩
  · rw [if_neg hle, Ideal.top_mul] at hh
    generalize (if a ≤ c then c.map φ else ⊤) = εa at ha
    generalize (if b ≤ c then c.map φ else ⊤) = εb at hb
    rw [ha, hb] at hh
    exact ⟨εa * εb * g.map φ, by rw [← hh]; ring⟩

theorem le_of_stalkIdeal_le {Y : Scheme.{u}} {A B : Y.IdealSheafData} (h : ∀ x, stalkIdeal A x ≤ stalkIdeal B x) : A ≤ B := by
  rw [Scheme.IdealSheafData.le_def]
  intro U
  rw [U.2.ideal_le_iff]
  intro x hx
  rw [← Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.InvertibleIdealPullback.stalkIdeal_eq_map_germ A x U hx, ← Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.InvertibleIdealPullback.stalkIdeal_eq_map_germ B x U hx]
  exact h x

theorem mem_supportUnion {X : Scheme.{u}} (Ex : List X.IdealSheafData) (x : X) :
    x ∈ supportUnion Ex ↔ ∃ D ∈ Ex, x ∈ (D.support : Set X) := by
  unfold supportUnion
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨Ex.get j, List.get_mem _ _, hj⟩
  · rintro ⟨D, hD, hx⟩
    obtain ⟨j, rfl⟩ := List.get_of_mem hD
    exact ⟨j, hx⟩

theorem stalkIdeal_eq_comap_of_stalkIdeal_comap_eq_top {X' X : Scheme.{u}} {f : X' ⟶ X} {C H : X.IdealSheafData} {H' : X'.IdealSheafData} (h : IsPrincipalTransform f C H H')
    {x' : X'} (hx : stalkIdeal (C.comap f) x' = ⊤) : stalkIdeal H' x' = stalkIdeal (H.comap f) x' := by
  rw [h x', hx]
  simp

def IsProductFactorizationOffExceptional {X : Scheme.{u}} {ι : Type} (s : BlowupSequenceState X ι) (i₀ i₁ i₂ : ι) : Prop :=
  (∀ i, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (s.M i)) ∧
    (∀ x, stalkIdeal (s.M i₁) x * stalkIdeal (s.M i₂) x ∣ stalkIdeal (s.M i₀) x) ∧
    ∀ x, x ∉ supportUnion s.Ex → stalkIdeal (s.M i₀) x = stalkIdeal (s.M i₁) x * stalkIdeal (s.M i₂) x

theorem isProductFactorizationOffExceptional_of_isAdmissibleBlowupStep {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) (Z : Set X) {ι : Type}
    (s t : BlowupSequenceState X ι) [IsLocallyNoetherian t.W] (i₀ i₁ i₂ : ι) (hs : IsProductFactorizationOffExceptional s i₀ i₁ i₂) (h : IsAdmissibleBlowupStep p Z s t) : IsProductFactorizationOffExceptional t i₀ i₁ i₂ := by
  obtain ⟨hEC, hI1, hI2⟩ := hs
  obtain ⟨C, f, hf, hC, -, -, hM, Ex', hE, hEx⟩ := h
  refine ⟨fun i => PrincipalTransformCartier.isLocallyGeneratedByNonZeroDivisor_of_isPrincipalTransform f C _ _ hf (hEC i) (hM i), fun x' => ?_, fun x' hx' => ?_⟩
  · obtain ⟨e, he, hEe⟩ := PrincipalTransformUniqueness.exists_nonZeroDivisor_stalkIdeal_eq_span hf.1 x'
    have key : ∀ i, Ideal.map (f.stalkMap x').hom (stalkIdeal (s.M i) (f.base x')) =
        (if stalkIdeal (s.M i) (f.base x') ≤ stalkIdeal C (f.base x') then
          Ideal.map (f.stalkMap x').hom (stalkIdeal C (f.base x')) else ⊤) * stalkIdeal (t.M i) x' := fun i => by
      rw [← ElkikReduction.InvertibleIdealPullback.stalkIdeal_comap, ← ElkikReduction.InvertibleIdealPullback.stalkIdeal_comap]
      exact hM i x'
    rw [ElkikReduction.InvertibleIdealPullback.stalkIdeal_comap] at hEe
    exact mul_dvd_of_map_eq_span_mul (f.stalkMap x').hom _ _ _ (stalkIdeal C (f.base x')) _ _ _ (PrincipalTransformColon.stalkIdeal_eq_top_or_isPrime_of_smooth (s.π ≫ p) C hC _) e he hEe
      (hI1 (f.base x')) (key i₁) (key i₂) (key i₀)
  · rw [mem_supportUnion] at hx'
    have hCtop : stalkIdeal (C.comap f) x' = ⊤ := by
      by_contra hne
      exact hx' ⟨C.comap f, by rw [hEx]; exact List.mem_append_right _ (List.mem_singleton.2 rfl), (ElkikReduction.memSupportIffStalkIdealNeTop _ _ x').2 hne⟩
    have hx : f.base x' ∉ supportUnion s.Ex := by
      rw [mem_supportUnion]
      rintro ⟨D, hD, hxD⟩
      obtain ⟨D', hD', hR⟩ := BoundarySupportPreimage.exists_related_of_mem_left hE D hD
      rcases BoundarySupportPreimage.mem_support_or_map_mem_center_of_isPrincipalTransform hR hxD with h1 | h1
      · exact hx' ⟨D', by rw [hEx]; exact List.mem_append_left _ hD', h1⟩
      · exact (ElkikReduction.memSupportIffStalkIdealNeTop _ _ x').1 ((BoundarySupportPreimage.mem_support_comap_iff f C x').2 h1) hCtop
    rw [stalkIdeal_eq_comap_of_stalkIdeal_comap_eq_top (hM i₀) hCtop, stalkIdeal_eq_comap_of_stalkIdeal_comap_eq_top (hM i₁) hCtop, stalkIdeal_eq_comap_of_stalkIdeal_comap_eq_top (hM i₂) hCtop, ElkikReduction.InvertibleIdealPullback.stalkIdeal_comap, ElkikReduction.InvertibleIdealPullback.stalkIdeal_comap,
      ElkikReduction.InvertibleIdealPullback.stalkIdeal_comap, hI2 _ hx, Ideal.map_mul]

theorem exists_eq_mul_mul_of_isProductFactorizationOffExceptional {X : Scheme.{u}} {ι : Type} (t : BlowupSequenceState X ι) [IsLocallyNoetherian t.W] (i₀ i₁ i₂ : ι) (ht : IsProductFactorizationOffExceptional t i₀ i₁ i₂) :
    ∃ G : t.W.IdealSheafData, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor G ∧ (G.support : Set t.W) ⊆ supportUnion t.Ex ∧
      t.M i₀ = t.M i₁ * t.M i₂ * G := by
  obtain ⟨hEC, hI1, hI2⟩ := ht
  have hAB : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (t.M i₁ * t.M i₂) := Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.LocallyPrincipalLift.isLocallyPrincipalNonZeroDivisor_mul (hEC i₁) (hEC i₂)
  have hle : t.M i₀ ≤ t.M i₁ * t.M i₂ := le_of_stalkIdeal_le fun x => by
    rw [ElkikReduction.InvertibleStalkIdeal.stalkIdeal_mul]
    exact Ideal.le_of_dvd (hI1 x)
  obtain ⟨G, hG⟩ := ElkikReduction.exists_eq_mul_of_le_effectiveCartier t.W _ _ hAB hle
  refine ⟨G, Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.LocallyPrincipalLift.isLocallyPrincipalNonZeroDivisor_right_of_mul (hG ▸ hEC i₀), fun x hx => ?_, hG⟩
  by_contra hne
  refine (ElkikReduction.memSupportIffStalkIdealNeTop _ G x).1 hx ?_
  obtain ⟨e, he, hEe⟩ := PrincipalTransformUniqueness.exists_nonZeroDivisor_stalkIdeal_eq_span hAB x
  have h1 := hI2 x hne
  rw [← ElkikReduction.InvertibleStalkIdeal.stalkIdeal_mul, hG, ElkikReduction.InvertibleStalkIdeal.stalkIdeal_mul, hEe] at h1
  exact ElkikReduction.InvertibleStalkIdeal.eq_top_of_span_eq_span_mul he _ h1.symm

end ProductFactorizationOffExceptional

theorem admissibleSequenceTransformMul : AdmissibleSequenceTransformMul.{u} := by
  intro k _ _ X p _ _ _ Z ι M Ex t ht hM i₀ i₁ i₂ h0
  have hN : ∀ s : BlowupSequenceState X ι, IsReachableByAdmissibleBlowups p Z (BlowupSequenceState.initial M Ex) s → IsLocallyNoetherian s.W := fun s hs => by
    obtain ⟨-, hft, -, -⟩ := admissibleSequenceSmooth k X p Z ι M Ex s hs
    exact LocallyOfFiniteType.isLocallyNoetherian (s.π ≫ p)
  have hInv : ProductFactorizationOffExceptional.IsProductFactorizationOffExceptional t i₀ i₁ i₂ := by
    induction ht with
    | refl =>
      have h1 : ∀ x, stalkIdeal (M i₀) x = stalkIdeal (M i₁) x * stalkIdeal (M i₂) x := fun x => by
        rw [h0, ElkikReduction.InvertibleStalkIdeal.stalkIdeal_mul]
      exact ⟨hM, fun x => (h1 x) ▸ dvd_rfl, fun x _ => h1 x⟩
    | @tail s t hs hst ih =>
      have := hN t (hs.tail hst)
      exact ProductFactorizationOffExceptional.isProductFactorizationOffExceptional_of_isAdmissibleBlowupStep p Z s t i₀ i₁ i₂ ih hst
  have := hN t ht
  exact ProductFactorizationOffExceptional.exists_eq_mul_mul_of_isProductFactorizationOffExceptional t i₀ i₁ i₂ hInv

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction
