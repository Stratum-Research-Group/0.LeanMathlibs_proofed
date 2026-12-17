import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.QuasiProjectiveOpenSubspace
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PassesToOpenModel
universe u

namespace PassesToOpenModel
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem nonempty_quasiProjectiveSections_of_isQuasiProjectiveOn {j : ℕ} (F : EquivariantBoundaryVariety k K j) (h : IsQuasiProjectiveOn F.G F.X) (hne : F.X.Nonempty) :
    Nonempty (QuasiProjectiveSections F) := by
  obtain ⟨T, hTf, hT, hcov⟩ := h
  have : Finite T := hTf.to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin T
  obtain ⟨R₀, hR₀⟩ := hne
  obtain ⟨t₀, ht₀, -⟩ := hcov R₀ hR₀
  have hn : n = (n - 1) + 1 := by
    have hpos : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · exact absurd (e ⟨t₀, ht₀⟩).2 (by omega)
      · exact h0
    omega
  let s : Fin ((n - 1) + 1) → K := fun i => (e.symm (Fin.cast hn.symm i)).1
  have hsT : ∀ i, s i ∈ T := fun i => (e.symm _).2
  have hsurj : ∀ t ∈ T, ∃ i, s i = t := fun t ht =>
    ⟨Fin.cast hn (e ⟨t, ht⟩), by simp [s]⟩
  have hall : ∀ (P : K → Prop), (∀ l, P (s l)) ↔ ∀ t ∈ T, P t := fun P =>
    ⟨fun h t ht => by obtain ⟨i, rfl⟩ := hsurj t ht; exact h i, fun h l => h _ (hsT l)⟩
  refine ⟨⟨n - 1, s, fun i => (hT _ (hsT i)).1, fun i => (hT _ (hsT i)).2.1,
    fun i => ?_, fun R hR => ?_⟩⟩
  · obtain ⟨B, hBc, hBi, hBD⟩ := (hT _ (hsT i)).2.2
    refine ⟨B, hBc, hBi, ?_⟩
    rw [hBD]
    ext R
    exact and_congr_right fun _ => (hall (fun t => t / s i ∈ R)).symm
  · obtain ⟨t, ht, hrat⟩ := hcov R hR
    obtain ⟨i, rfl⟩ := hsurj t ht
    exact ⟨i, (hall (fun t' => t' / s i ∈ R)).2 hrat⟩

end PassesToOpenModel

theorem passesToOpenModel_of_chartAxioms (k : Type u) [CommRing k] (hB : ChartAxioms k) (hV : VarietyProperties k) (hId : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) :
    PassesToOpenModel k := by
  intro K _ _ _ j F J V' F' hQ hJ hV'W hne hGV hX hG _
  obtain ⟨Q⟩ := hQ
  have hJi : IsCoherentIdeal F.X J := hJ.1
  obtain ⟨hWv, -, -, hWinv⟩ := hN.var F.var hJi
  have hqW := isQuasiProjectiveOn_normalizedBlowup hB hV hId hN F Q hJi hJ.2.1
  have hq := isQuasiProjectiveOn_of_isOpenSubspace hB hV hId hWv (hWinv F.G F.inv hJ.2.1) hqW hV'W hGV hne
  subst hX
  rw [← hG] at hq
  exact nonempty_quasiProjectiveSections_of_isQuasiProjectiveOn F' hq hne

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
