import LargeCharacteristic.Excellent.Descent.DescentTheorem
import LargeCharacteristic.CharZero.Defs
import LargeCharacteristic.CharZero.ClassDDIndependence
import LargeCharacteristic.CharZero.CompletionFacts
import LargeCharacteristic.CharZero.ExcDescentCompletion

noncomputable section

universe u

open IsLocalRing LargeCharacteristic.Descent

namespace LargeCharacteristic.CharZero

private theorem excDescentAcc_mem_costSet {D : Type u} [CommRing D] [IsLocalRing D]
    [CharZero (ResidueField D)] {N : ℕ} [NeZero N] (hD : IsClassDD D) (g : Gauge N)
    (hg : GoodLarge g) (hdim : ringKrullDim D < N) :
    (ClassDD.inv D g).toReal ∈ g.costSet (ClassDD.mu D) ∧ ClassDD.inv D g ≠ ⊤ := by
  classical
  obtain ⟨n, φ, m, x, f, c, C, hφ, hx, hf, hJ⟩ :=
    LargeCharacteristic.CharZero.ClassDD.exists_optimal hD g hg hdim
  have hinv : ClassDD.inv D g = ENNReal.ofReal (g.psi C.w) := by
    rw [LargeCharacteristic.CharZero.ClassDD.inv_eq_inv hD g hg hdim hφ hx hf, hJ.2]
  have hn : n ≤ N := by
    have := LocalInvariant.card_lt_of_isProjection hD hφ.isProjection hdim
    simp only [Fintype.card_fin] at this
    omega
  have hdeg : f.deg = ClassDD.mu D := by
    rw [hf.deg_eq, LargeCharacteristic.ClassDD.projectionRank_eq_mu hD hφ]
  refine ⟨?_, by rw [hinv]; exact ENNReal.ofReal_ne_top⟩
  rw [hinv, ENNReal.toReal_ofReal (g.psi_nonneg C.nonneg), ← hdeg]
  obtain ⟨ψ, hψ⟩ := FormalInverseFunction.isStraightenable_of_isParameters C.isParameters
  let EE : Set ((Fin n →₀ ℕ) × ℕ) := {x' | 1 ≤ x'.2 ∧ x'.2 ≤ f.deg ∧ ∃ i,
    MvPowerSeries.coeff x'.1 (ψ ((Polynomial.taylor (c i) (f.f i)).coeff (f.deg - x'.2))) ≠ 0}
  refine ⟨n, hn, EE, fun x' hx' => ⟨hx'.1, hx'.2.1⟩, ⟨⟨C.w, ?_, rfl⟩, ?_⟩⟩
  · refine ⟨fun s => ⟨C.nonneg s, hJ.1.1 s⟩, ?_⟩
    rintro ⟨b, l⟩ ⟨hl, hlμ, i, hb⟩
    exact (C.mem_ideal_iff hψ l _).1 (hJ.1.2 i l hl hlμ) b hb
  · rintro _ ⟨w', hw', rfl⟩
    let C' : Centre (Fin n) (ResidueField D) := ⟨C.Y, w', C.isParameters, fun s => (hw'.1 s).1⟩
    have hC' : f.Admissible c C' := by
      refine ⟨fun s => (hw'.1 s).2, fun i l hl hlμ => ?_⟩
      exact (C'.mem_ideal_iff hψ l _).2 fun b hb => hw'.2 (b, l) ⟨hl, hlμ, i, hb⟩
    have h1 := f.inv_le g hC'
    rw [← hJ.2] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (g.psi_nonneg fun s => (hw'.1 s).1)).1 h1

variable {k : Type u} [Field k] [CharZero k] {d : ℕ}

theorem acc_inv (g : Gauge (d + 2)) (hg : GoodLarge g) (μ₀ : ℕ) (s : ℕ → ENNReal)
    (hs : ∀ i, ∃ (O : Type u) (_ : CommRing O) (_ : IsLocalRing O) (_ : IsNoetherianRing O)
      (_ : Algebra k O), Excellent.ExcLocal k d O ∧ mu O ≤ μ₀ ∧ inv g O = s i)
    (hmono : Monotone s) : ∃ i₀, ∀ i, i₀ ≤ i → s i = s i₀ := by
  classical
  have hmem : ∀ i, s i ≠ ⊤ ∧ (s i).toReal ∈ g.costSet μ₀ := by
    intro i
    obtain ⟨O, _, _, _, _, hO, hmu, hinv⟩ := hs i
    have : CharZero (ResidueField (Completion O)) :=
      charZero_of_injective_ringHom (f := (residue (Completion O)).comp
        ((algebraMap O (Completion O)).comp (algebraMap k O))) (RingHom.injective _)
    have hD := LargeCharacteristic.CharZero.isClassDD_completion hO
    have hdim : ringKrullDim (Completion O) < ((d + 2 : ℕ) : WithBot ℕ∞) := by
      rw [LargeCharacteristic.CharZero.completion_ringKrullDim O]
      exact lt_of_le_of_lt hO.dim_le (by exact_mod_cast (by omega : d + 1 < d + 2))
    obtain ⟨h1, h2⟩ := excDescentAcc_mem_costSet hD g hg hdim
    rw [← hinv]
    exact ⟨h2, g.costSet_mono hmu h1⟩
  by_contra hcon
  push Not at hcon
  choose nxt hle hne using hcon
  let φ : ℕ → ℕ := fun k => Nat.rec 0 (fun _ j => nxt j) k
  have hφs : ∀ k, φ (k + 1) = nxt (φ k) := fun k => rfl
  have hlt : ∀ j, s j < s (nxt j) := fun j => lt_of_le_of_ne (hmono (hle j)) (hne j).symm
  apply g.costSet_not_strictMono μ₀
  refine ⟨fun k => (s (φ k)).toReal, strictMono_nat_of_lt_succ fun k => ?_, fun k => (hmem _).2⟩
  show (s (φ k)).toReal < (s (φ (k + 1))).toReal
  rw [hφs]
  exact ENNReal.toReal_strict_mono (hmem _).1 (hlt _)

end LargeCharacteristic.CharZero

end
