import LargeCharacteristic.Descent.Completion
import LargeCharacteristic.LocalInvariant.BaseChangeSemicontinuity
import LargeCharacteristic.Foundations.GaugeACC
import LargeCharacteristic.Foundations.Dimension
import LargeCharacteristic.CentreIdealFacts
import LargeCharacteristic.FormalInverseFunction

noncomputable section

namespace LargeCharacteristic

namespace Descent

open IsLocalRing

universe u

private theorem acc_mem_costSet {D : Type u} [CommRing D] [IsLocalRing D] {p : ℕ} [Fact p.Prime]
    [CharP (ResidueField D) p] {N : ℕ} [NeZero N] (hD : IsClassDD D) (g : Gauge N)
    (hg : g.Good p) (hdim : ringKrullDim D < N) :
    (ClassDD.inv D g).toReal ∈ g.costSet (ClassDD.mu D) ∧ ClassDD.inv D g ≠ ⊤ := by
  classical
  obtain ⟨n, φ, m, x, f, c, C, hφ, hx, hf, hJ⟩ := ClassDD.exists_optimal hD g hg hdim
  have hinv : ClassDD.inv D g = ENNReal.ofReal (g.psi C.w) := by
    rw [ClassDD.inv_eq_inv hD g hg hdim hφ hx hf, hJ.2]
  have hn : n ≤ N := by
    have := LocalInvariant.card_lt_of_isProjection hD hφ.isProjection hdim
    simp only [Fintype.card_fin] at this
    omega
  have hdeg : f.deg = ClassDD.mu D := by rw [hf.deg_eq, ClassDD.projectionRank_eq_mu hD hφ]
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

variable {k : Type u} [Field k] {d : ℕ} {p : ℕ} [Fact p.Prime] [CharP k p]

theorem acc_inv (g : Gauge (d + 2)) (hg : g.Good p) (μ₀ : ℕ) (s : ℕ → ENNReal)
    (hs : ∀ i, ∃ (O : Type u) (_ : CommRing O) (_ : IsLocalRing O) (_ : IsNoetherianRing O)
      (_ : Algebra k O), EFTLocal k d O ∧ mu O ≤ μ₀ ∧ inv g O = s i)
    (hmono : Monotone s) : ∃ i₀, ∀ i, i₀ ≤ i → s i = s i₀ := by
  classical
  have hmem : ∀ i, s i ≠ ⊤ ∧ (s i).toReal ∈ g.costSet μ₀ := by
    intro i
    obtain ⟨O, _, _, _, _, hO, hmu, hinv⟩ := hs i
    have : CharP O p := charP_of_injective_ringHom (algebraMap k O).injective p
    have : CharP (ResidueField (Completion O)) p :=
      charP_of_injective_ringHom ((residue (Completion O)).comp (algebraMap k (Completion O))).injective p
    have hD := isClassDD_completion p hO
    have hdim : ringKrullDim (Completion O) < ((d + 2 : ℕ) : WithBot ℕ∞) := by
      rw [completion_ringKrullDim O p]
      exact lt_of_le_of_lt hO.dim_le (by exact_mod_cast (by omega : d + 1 < d + 2))
    obtain ⟨h1, h2⟩ := acc_mem_costSet hD g hg hdim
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

end Descent

end LargeCharacteristic

end
