import LargeCharacteristic.Invariant.Admissible
import LargeCharacteristic.LimitLemma.GoodReduction

noncomputable section

namespace LargeCharacteristic

namespace MonicSystem

open LimitLemma

universe u

variable {p : ℕ} {ι : Type*}

theorem translationAdmissible_taylor_map {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R')
    (r : R) (f : Polynomial R) :
    Polynomial.taylor (φ r) (f.map φ) = (Polynomial.taylor r f).map φ := by
  simp [Polynomial.taylor_apply, Polynomial.map_comp]

theorem translationAdmissible_coeff_mem_idealL {n : ℕ} (S : Setting.{u} p n)
    (F : MonicSystem S.Lam ι) (c : ι → S.BB) (hadm : (F.map S.io).Admissible c S.centre)
    (ĉ : ι → S.Lam) (hĉ : ∀ i, S.io (ĉ i) - c i ∈ S.centre.ideal 1) (i : ι) (l : ℕ)
    (hl1 : 1 ≤ l) (hl : l ≤ F.deg) :
    (Polynomial.taylor (ĉ i) (F.f i)).coeff (F.deg - l) ∈ S.idealL l := by
  have h := (admissible_of_sub_mem (F.map S.io) hadm (c' := fun i => S.io (ĉ i)) hĉ).2 i l hl1
    (by simpa using hl)
  simp only [map_f, map_deg, translationAdmissible_taylor_map, Polynomial.coeff_map] at h
  exact Ideal.mem_comap.2 h

theorem translationAdmissible_of_goodReduction {n : ℕ} (S : Setting.{u} p n)
    (F : MonicSystem S.Lam ι) (c : ι → S.BB) (hadm : (F.map S.io).Admissible c S.centre)
    (Xc : Fin n → S.Lam) (hX : S.IsCoordinates Xc)
    (hev : ∀ s, 0 < S.centre.w s → S.ev (Xc s) = 0) (C' : Centre (Fin n) S.K')
    (hY : C'.Y = S.recentred Xc) (hw' : C'.w = S.centre.w) (hE : S.centre.Equiv C')
    (ĉ : ι → S.Lam)
    (_hĉ0 : ∀ i, PowerSeries.constantCoeff (R := S.k) (MvPowerSeries.constantCoeff (ĉ i)) = 0)
    (hĉ : ∀ i, S.io (ĉ i) - c i ∈ S.centre.ideal 1) :
    (∃ V : Centre (Fin n) S.k, V.Y = (fun s => S.red (Xc s)) ∧ V.w = S.centre.w ∧
        (F.map S.red).Admissible (fun i => S.red (ĉ i)) V) ∧
      ∀ i (l : ℕ), 1 ≤ l → l ≤ F.deg →
        (Polynomial.taylor (ĉ i) (F.f i)).coeff (F.deg - l) ∈
          Ideal.span {h | ∃ b : Fin n →₀ ℕ, (l : ℝ) ≤ exponentWeight S.centre.w b ∧
            ∏ s, Xc s ^ b s = h} := by
  refine ⟨⟨⟨fun s => S.red (Xc s), S.centre.w, hX, S.centre.nonneg⟩, rfl, rfl, ?_⟩, ?_⟩
  · refine ⟨fun s => hadm.1 s, fun i l hl1 hl => ?_⟩
    simp only [map_f, map_deg] at hl ⊢
    rw [translationAdmissible_taylor_map, Polynomial.coeff_map]
    have hmem := translationAdmissible_coeff_mem_idealL S F c hadm ĉ hĉ i l hl1 hl
    have hF : S.red ((Polynomial.taylor (ĉ i) (F.f i)).coeff (F.deg - l)) ∈ S.Fbar l :=
      Ideal.mem_map_of_mem _ hmem
    rwa [S.Fbar_eq_of_goodReduction hX hev C' hY hw' hE
      ⟨fun s => S.red (Xc s), S.centre.w, hX, S.centre.nonneg⟩ rfl rfl] at hF
  · intro i l hl1 hl
    have hmem := translationAdmissible_coeff_mem_idealL S F c hadm ĉ hĉ i l hl1 hl
    rw [S.idealL_eq_of_goodReduction hX hev C' hY hw' hE] at hmem
    refine Ideal.span_mono ?_ hmem
    rintro _ ⟨e, _, hae, rfl⟩
    exact ⟨e, hae, rfl⟩

end MonicSystem

end LargeCharacteristic

end
