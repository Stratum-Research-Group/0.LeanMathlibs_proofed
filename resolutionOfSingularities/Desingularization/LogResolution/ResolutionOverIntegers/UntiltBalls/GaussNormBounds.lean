import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.TeichmullerMulCoefficients
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

open NNReal

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

namespace GaussNormMultiplicativity

variable (V : PerfectCompleteValuation p O) {n : ℕ}

lemma memSpanTeichmullerAdd_one {Φ' g : MvPowerSeries (Fin n) (WittVector p O)} (hg : IsRestricted V g) :
    MemSpanTeichmullerAdd V Φ' 1 g :=
  ⟨g, 0, hg, isRestricted_zero V, by simp⟩

lemma gaussNorm_le_of_memSpanTeichmullerAdd {Φ' g : MvPowerSeries (Fin n) (WittVector p O)} {c : O} (h : MemSpanTeichmullerAdd V Φ' c g) :
    gaussNorm V Φ' g ≤ V.v c :=
  csInf_le (OrderBot.bddBelow _) ⟨c, h, rfl⟩

lemma gaussNorm_le_one {Φ' g : MvPowerSeries (Fin n) (WittVector p O)} (hg : IsRestricted V g) :
    gaussNorm V Φ' g ≤ 1 := by
  simpa using gaussNorm_le_of_memSpanTeichmullerAdd V (memSpanTeichmullerAdd_one V (Φ' := Φ') hg)

lemma le_gaussNorm_of_forall_memSpanTeichmullerAdd {Φ' g : MvPowerSeries (Fin n) (WittVector p O)} (hg : IsRestricted V g) {r : ℝ≥0}
    (h : ∀ c, MemSpanTeichmullerAdd V Φ' c g → r ≤ V.v c) : r ≤ gaussNorm V Φ' g := by
  refine le_csInf ⟨_, ⟨1, memSpanTeichmullerAdd_one V hg, rfl⟩⟩ ?_
  rintro _ ⟨c, hc, rfl⟩
  exact h c hc

lemma memSpanTeichmullerAdd_mono {Φ' g : MvPowerSeries (Fin n) (WittVector p O)} {c d : O} (h : MemSpanTeichmullerAdd V Φ' c g)
    (hcd : V.v c ≤ V.v d) : MemSpanTeichmullerAdd V Φ' d g := by
  obtain ⟨t, rfl⟩ := V.dvd_of_le c d hcd
  obtain ⟨g', k, hg', hk, rfl⟩ := h
  refine ⟨algebraMap (WittVector p O) _ (WittVector.teichmuller p t) * g', k,
    isRestricted_mul V (isRestricted_algebraMap V _) hg', hk, ?_⟩
  simp only [map_mul]; ring

lemma memSpanTeichmullerAdd_teichmuller_mul_add {Φ' g x k : MvPowerSeries (Fin n) (WittVector p O)} {c e : O}
    (hx : MemSpanTeichmullerAdd V Φ' c x) (hk : IsRestricted V k)
    (hg : g = algebraMap (WittVector p O) _ (WittVector.teichmuller p e) * x + Φ' * k) :
    MemSpanTeichmullerAdd V Φ' (e * c) g := by
  obtain ⟨x', k', hx', hk', rfl⟩ := hx
  refine ⟨x', algebraMap (WittVector p O) _ (WittVector.teichmuller p e) * k' + k, hx',
    isRestricted_add V (isRestricted_mul V (isRestricted_algebraMap V _) hk') hk, ?_⟩
  rw [hg]; simp only [map_mul]; ring

lemma memSpanTeichmullerAdd_mul {Φ' x y : MvPowerSeries (Fin n) (WittVector p O)} {c : O} (hx : MemSpanTeichmullerAdd V Φ' c x)
    (hy : IsRestricted V y) : MemSpanTeichmullerAdd V Φ' c (x * y) := by
  obtain ⟨x', k, hx', hk, rfl⟩ := hx
  exact ⟨x' * y, k * y, isRestricted_mul V hx' hy, isRestricted_mul V hk hy, by ring⟩

lemma gaussNorm_mul_le_left {Φ' x y : MvPowerSeries (Fin n) (WittVector p O)} (hx : IsRestricted V x)
    (hy : IsRestricted V y) :
    gaussNorm V Φ' (x * y) ≤ gaussNorm V Φ' x :=
  le_gaussNorm_of_forall_memSpanTeichmullerAdd V hx (fun c hc => gaussNorm_le_of_memSpanTeichmullerAdd V (memSpanTeichmullerAdd_mul V hc hy))

lemma exists_max_valuation_coeff_zero {g : MvPowerSeries (Fin n) (WittVector p O)} (hg : IsRestricted V g) (π₀ : O) {ϖ₁ : O}
    (h1 : ϖ₁ ≠ 0) (hv1 : V.v ϖ₁ < 1) :
    ∃ d : O, V.v ϖ₁ ≤ V.v d ∧ V.v π₀ ≤ V.v d ∧
      (∀ I, V.v ((WittVector.constantCoeff : WittVector p O →+* O)
        (MvPowerSeries.coeff I g)) ≤ V.v d) ∧
      (V.v d = V.v ϖ₁ ∨ V.v d = V.v π₀ ∨
        ∃ I, d = (WittVector.constantCoeff : WittVector p O →+* O)
          (MvPowerSeries.coeff I g)) := by
  classical
  have hT := isRestrictedMod_of_isRestricted V hg ϖ₁ h1 hv1 1
  set s : Finset O := insert ϖ₁ (insert π₀ (hT.toFinset.image
    (fun I => (WittVector.constantCoeff : WittVector p O →+* O)
      (MvPowerSeries.coeff I g)))) with hs
  obtain ⟨d, hd, hmax⟩ := s.exists_max_image (fun x => V.v x) ⟨ϖ₁, Finset.mem_insert_self _ _⟩
  refine ⟨d, hmax _ (Finset.mem_insert_self _ _),
    hmax _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)), ?_, ?_⟩
  · intro I
    by_cases hI : MvPowerSeries.coeff I g ∈ idealPPowTeichmuller ϖ₁ 1
    · exact le_trans (UntiltDomain.v_le_of_dvd V (dvd_coeff_zero_of_mem_idealPPowTeichmuller (m := 0) hI))
        (hmax _ (Finset.mem_insert_self _ _))
    · apply hmax
      apply Finset.mem_insert_of_mem
      apply Finset.mem_insert_of_mem
      exact Finset.mem_image_of_mem _ (by simpa using hI)
  · rw [hs, Finset.mem_insert, Finset.mem_insert, Finset.mem_image] at hd
    rcases hd with rfl | rfl | ⟨I, -, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨I, rfl⟩)

lemma gaussNorm_teichmuller_mul_add {Φ' g x k : MvPowerSeries (Fin n) (WittVector p O)} {e : O} (he : e ≠ 0)
    (hξc : ∀ z, MvPowerSeries.constantCoeff Φ' * z ∈
        Ideal.span {WittVector.teichmuller p e} →
      z ∈ Ideal.span {WittVector.teichmuller p e})
    (hgr : IsRestricted V g) (hx : IsRestricted V x) (hk : IsRestricted V k)
    (hg : g = algebraMap (WittVector p O) _ (WittVector.teichmuller p e) * x + Φ' * k) :
    gaussNorm V Φ' g = V.v e * gaussNorm V Φ' x := by
  have hve : 0 < V.v e := pos_iff_ne_zero.2 (fun h => he (V.eq_zero e h))
  have h1 : gaussNorm V Φ' g / V.v e ≤ gaussNorm V Φ' x := le_gaussNorm_of_forall_memSpanTeichmullerAdd V hx (fun c hc => by
    rw [div_le_iff₀ hve, mul_comm]
    exact (gaussNorm_le_of_memSpanTeichmullerAdd V (memSpanTeichmullerAdd_teichmuller_mul_add V hc hk hg)).trans_eq (map_mul _ _ _))
  have hle : gaussNorm V Φ' g ≤ V.v e * gaussNorm V Φ' x := by
    rw [mul_comm]; exact (div_le_iff₀ hve).1 h1
  refine le_antisymm hle (le_gaussNorm_of_forall_memSpanTeichmullerAdd V hgr (fun c' hc' => ?_))
  by_cases hce : V.v e ≤ V.v c'
  · exact le_trans (mul_le_of_le_one_right zero_le (gaussNorm_le_one V hx)) hce
  · push Not at hce
    obtain ⟨s, rfl⟩ := V.dvd_of_le c' e hce.le
    obtain ⟨u, w, hu, hw, hgu⟩ := hc'
    have hxs : MemSpanTeichmullerAdd V Φ' s x :=
      memSpanTeichmullerAdd_of_teichmuller_mul_eq V he hξc hu (isRestricted_sub V hw hk) (by linear_combination hgu - hg)
    rw [map_mul]
    exact mul_le_mul_of_nonneg_left (gaussNorm_le_of_memSpanTeichmullerAdd V hxs) zero_le

end GaussNormMultiplicativity

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
