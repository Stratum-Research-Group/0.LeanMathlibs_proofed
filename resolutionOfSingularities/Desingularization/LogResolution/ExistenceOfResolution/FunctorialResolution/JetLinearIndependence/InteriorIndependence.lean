import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetLinearIndependence.DifferentialCriterion
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetLinearIndependence.DifferentialsBasis
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetLinearIndependence.MinorsAndPrimes
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPsiPositivity.DistinguishedPrimes
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPsiPositivity.IndependenceConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SchwarzLinearDecomposition
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetLinearIndependence.InteriorIndependence
open AlgebraicGeometry KaehlerDifferential

universe u

section

section

variable {p : ℕ} [hp : Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetLinearIndependence.natCast_not_mem_span (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) (n : ℕ) (hn : ¬ p ∣ n) :
    (n : WittVector p O) ∉ Ideal.span {ξ} := by
  intro hmem
  obtain ⟨-, hmul, hadd, -, hzero, hle1, -, -, -, hunit, hp1⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp ξ hξ
  have hcop : Nat.Coprime n p := Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr hn)
  have h := congrArg (Int.cast : ℤ → WittVector p O) (Nat.gcd_eq_gcd_ab n p)
  rw [hcop.gcd_eq_one] at h
  push_cast at h
  have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (1 : WittVector p O) = 1 := hunit 1 isUnit_one
  have h0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (n : WittVector p O) = 0 := (hzero _).mpr hmem
  have h2 := hadd ((n : WittVector p O) * ((Nat.gcdA n p : ℤ) : WittVector p O))
    ((p : WittVector p O) * ((Nat.gcdB n p : ℤ) : WittVector p O))
  rw [← h, h1, hmul, hmul, h0, zero_mul] at h2
  have h3 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (p : WittVector p O) * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ ((Nat.gcdB n p : ℤ) : WittVector p O) < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right' (hle1 _)) hp1
  have h4 : max 0 (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (p : WittVector p O) * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ ((Nat.gcdB n p : ℤ) : WittVector p O)) < 1 :=
    max_lt (by norm_num) h3
  exact absurd (lt_of_le_of_lt h2 h4) (lt_irrefl _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetLinearIndependence.exists_eq_sq_mul_of_mem_comap_sq {S : Type u} [CommRing S] (j : S →+* WittVector p O) (ξ : WittVector p O) {x : S}
    (hx : x ∈ (Ideal.comap j (Ideal.span {ξ})) ^ 2) : ∃ y, j x = ξ ^ 2 * y := by
  have hle : Ideal.map j ((Ideal.comap j (Ideal.span {ξ})) ^ 2) ≤ Ideal.span {ξ} ^ 2 := by
    rw [Ideal.map_pow]; exact Ideal.pow_right_mono Ideal.map_comap_le 2
  have h2 := hle (Ideal.mem_map_of_mem j hx)
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at h2
  obtain ⟨y, hy⟩ := h2
  exact ⟨y, by rw [← hy, mul_comm]⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetLinearIndependence.linearIndependent_jets {V : Scheme.{u}} (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O)
    (hdist : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j (χ.C.equation p))) (τ₀ : Fin χ.n → O) (hlift : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift Vp χ.C j τ₀)
    (Jg : χ.S →+* MvPowerSeries (Fin χ.n) (WittVector p O)) (hJg : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension χ.C j Jg)
    (m : ℕ) (g : Fin m → χ.S) (ss : Fin m → WittVector p O) (hss : ∀ a, j (g a) = ss a * j (χ.C.equation p))
    (hind : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPsiPositivity.IndependentModSquare (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPsiPositivity.untiltPrime χ j) (χ.C.equation p) g)
    (μ : Fin m → WittVector p O)
    (hμ : ∀ i, ∑ a, μ a * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix χ.C Jg g ss a i ∈ Ideal.span {j (χ.C.equation p)})
    (q : χ.S) (cq : WittVector p O) (hq : q ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPsiPositivity.untiltPrime χ j) (hjq : j q = cq * j (χ.C.equation p))
    (hqκ : cq ∈ Ideal.span {j (χ.C.equation p)} → q ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPsiPositivity.untiltPrime χ j ^ 2)
    (hK0 : ∀ G ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPsiPositivity.untiltPrime χ j, D ℤ χ.S G ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPsiPositivity.untiltPrime χ j • (⊤ : Submodule χ.S Ω[χ.S⁄ℤ]) →
      ∃ t ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPsiPositivity.untiltPrime χ j, ∃ e, t * G - e * q ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPsiPositivity.untiltPrime χ j ^ 2) :
    ∀ a, μ a ∈ Ideal.span {j (χ.C.equation p)} := by
  classical
  set ξ := j (χ.C.equation p) with hξdef
  set P := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPsiPositivity.untiltPrime χ j with hPdef
  haveI : IsDomain O := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SchwarzLemmaLinearPart.isDomain Vp
  have hξ0 : ξ ≠ 0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SchwarzLemmaLinearPart.ne_zero_of_isDistinguished Vp hdist
  haveI : (Ideal.span {ξ}).IsPrime := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPsiPositivity.span_isPrime_of_distinguished Vp hdist
  haveI : P.IsPrime := Ideal.comap_isPrime j _
  obtain ⟨hteich, hmul, -, -, hzero, -, -, -, -, hunit, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp ξ hdist
  let π : WittVector p O →+* FractionRing (WittVector p O ⧸ Ideal.span {ξ}) :=
    (algebraMap (WittVector p O ⧸ Ideal.span {ξ}) _).comp (Ideal.Quotient.mk (Ideal.span {ξ}))
  have hπ : ∀ x, π x = 0 ↔ x ∈ Ideal.span {ξ} := fun x => by
    simp only [π, RingHom.comp_apply]
    rw [map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem]
  have hφ : ∀ x, (π.comp j) x = 0 ↔ x ∈ P := fun x => hπ (j x)
  have hcancel : ∀ a y : WittVector p O, ξ * a = ξ ^ 2 * y → a ∈ Ideal.span {ξ} := by
    intro a y h
    have : a = ξ * y := mul_left_cancel₀ hξ0 (by rw [h]; ring)
    rw [this]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  have hgP : ∀ a, g a ∈ P := fun a => by
    show j (g a) ∈ Ideal.span {ξ}
    rw [hss a]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  have hFP : χ.C.equation p ∈ P := Ideal.mem_comap.mpr (Ideal.subset_span rfl)
  set h : Fin (m + 1) → χ.S := Fin.snoc (α := fun _ => χ.S) g (χ.C.equation p) with hh
  set σ' : Fin (m + 1) → WittVector p O := Fin.snoc (α := fun _ => WittVector p O) ss 1 with hσ'
  have hjh : ∀ b, j (h b) = σ' b * ξ := by
    intro b; refine Fin.lastCases ?_ (fun a => ?_) b
    · simp [h, σ', ξ]
    · simp [h, σ', hss a, ξ]
  have hhP : ∀ b, h b ∈ P := by
    intro b; refine Fin.lastCases ?_ (fun a => ?_) b
    · simpa [h] using hFP
    · simpa [h] using hgP a
  set c : Matrix (Fin (m + 1)) (Fin χ.n) χ.S := fun b k => (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetLinearIndependence.differentialsBasis χ.C).repr (D ℤ χ.S (h b)) k with hc
  set ν' : Fin (m + 1) → WittVector p O := Fin.snoc (α := fun _ => WittVector p O) μ (-∑ a, μ a * ss a) with hν'
  have hν0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetLinearIndependence.coeffs_mem_prime_of_minor_not_mem (π.comp j) P hφ h ?hI c q hq (fun b => π (σ' b)) (π cq)
    (fun h0 => hqκ ((hπ cq).mp h0)) ?hK ?hσ (fun b => π (ν' b)) ?hν ?hνσ
  · intro a
    have := congrFun hν0 a.castSucc
    simp only [ν', Fin.snoc_castSucc, Pi.zero_apply] at this
    exact (hπ _).mp this
  case hI =>
    intro l t ht hsum
    rw [Fin.sum_univ_castSucc] at hsum
    simp only [h, Fin.snoc_castSucc, Fin.snoc_last] at hsum
    have hA : ∀ a : Fin m, l a.castSucc ∈ P := by
      refine hind (fun a : Fin m => l a.castSucc) t ht ?_
      have : t * ∑ a : Fin m, l a.castSucc * g a = t * (∑ a : Fin m, l a.castSucc * g a + l (Fin.last m) * χ.C.equation p) -
          (t * l (Fin.last m)) * χ.C.equation p := by ring
      rw [this]
      exact Ideal.sub_mem _ (Ideal.mem_sup_left hsum)
        (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)))
    have hlast : t * l (Fin.last m) * χ.C.equation p ∈ P ^ 2 := by
      have h2 : t * ∑ a : Fin m, l a.castSucc * g a ∈ P ^ 2 := by
        rw [pow_two]
        exact Ideal.mul_mem_left _ _ (Ideal.sum_mem _ fun a _ => Ideal.mul_mem_mul (hA a) (hgP a))
      have : t * l (Fin.last m) * χ.C.equation p =
          t * (∑ a : Fin m, l a.castSucc * g a + l (Fin.last m) * χ.C.equation p) - t * ∑ a : Fin m, l a.castSucc * g a := by ring
      rw [this]; exact Ideal.sub_mem _ hsum h2
    obtain ⟨y, hy⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetLinearIndependence.exists_eq_sq_mul_of_mem_comap_sq j ξ hlast
    have h3 : j t * j (l (Fin.last m)) ∈ Ideal.span {ξ} :=
      hcancel _ y (by rw [← hy, map_mul, map_mul]; ring)
    intro b
    refine Fin.lastCases ?_ (fun a => hA a) b
    rcases Ideal.IsPrime.mem_or_mem ‹_› h3 with h4 | h4
    · exact absurd (Ideal.mem_comap.mpr h4) ht
    · exact Ideal.mem_comap.mpr h4
  case hK =>
    intro l hl
    refine hK0 (∑ b, l b * h b) (Ideal.sum_mem _ fun b _ => Ideal.mul_mem_left _ _ (hhP b)) ?_
    have hD : D ℤ χ.S (∑ b, l b * h b) =
        ∑ k, (∑ b, l b * c b k) • D ℤ χ.S (χ.C.coord k) + ∑ b, h b • D ℤ χ.S (l b) := by
      simp only [map_sum, Derivation.leibniz]
      rw [Finset.sum_add_distrib]
      congr 1
      have : ∀ b, l b • D ℤ χ.S (h b) = ∑ k, (l b * c b k) • D ℤ χ.S (χ.C.coord k) := by
        intro b
        rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetLinearIndependence.differential_eq_sum_basis χ.C (h b), Finset.smul_sum]
        simp only [smul_smul, c]
      simp only [this]
      rw [Finset.sum_comm]
      simp only [Finset.sum_smul]
    rw [hD]
    exact Submodule.add_mem _ (Submodule.sum_mem _ fun k _ => Submodule.smul_mem_smul (hl k) trivial)
      (Submodule.sum_mem _ fun b _ => Submodule.smul_mem_smul (hhP b) trivial)
  case hσ =>
    intro l t e hmem
    obtain ⟨y, hy⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetLinearIndependence.exists_eq_sq_mul_of_mem_comap_sq j ξ hmem
    have h1 : j (t * ∑ b, l b * h b - e * q) = ξ * (j t * ∑ b, j (l b) * σ' b - j e * cq) := by
      rw [map_sub, map_mul, map_mul, map_sum, hjq]
      simp only [map_mul, hjh]
      have : ∑ b, j (l b) * (σ' b * ξ) = (∑ b, j (l b) * σ' b) * ξ := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ => by ring
      rw [this]; ring
    have h2 := hcancel _ y (by rw [← h1, hy])
    have h3 := (hπ _).mpr h2
    simp only [map_sub, map_mul, map_sum, sub_eq_zero] at h3
    simpa [RingHom.comp_apply] using h3
  case hν =>
    intro k
    have hjk : j (χ.C.logCoordOrOne k) ∉ Ideal.span {ξ} := by
      intro hm
      have hN := (hzero _).mpr hm
      unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne at hN
      split_ifs at hN with hk
      · obtain ⟨w, hw, hwe⟩ := hlift.1 k hk
        rw [hwe, hmul, hteich, hunit w hw, mul_one] at hN
        have hτ : τ₀ k ≠ 0 := by
          intro h0
          apply hlift.2.1
          refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
          rw [h0, zero_pow]
          exact Nat.one_le_iff_ne_zero.mp (χ.C.α_pos k hk)
        exact hτ (Vp.eq_zero _ hN)
      · rw [map_one, hunit 1 isUnit_one] at hN
        exact one_ne_zero hN
    have hrow : j (χ.C.logCoordOrOne k) * ∑ b, ν' b * j (c b k) = ∑ a, μ a * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix χ.C Jg g ss a k := by
      rw [Fin.sum_univ_castSucc]
      simp only [ν', c, h, Fin.snoc_castSucc, Fin.snoc_last, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix, Matrix.of_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetLinearIndependence.linearPart_eq_basis_repr χ.C j Jg hJg]
      simp only [neg_mul, Finset.sum_mul, mul_add, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
        mul_sub]
      exact Finset.sum_congr rfl fun a _ => by ring
    have hmem := hμ k
    rw [← hrow] at hmem
    rcases Ideal.IsPrime.mem_or_mem ‹_› hmem with h4 | h4
    · exact absurd h4 hjk
    · have := (hπ _).mpr h4
      simpa [map_sum, map_mul, RingHom.comp_apply] using this
  case hνσ =>
    have : ∑ b, ν' b * σ' b = 0 := by
      rw [Fin.sum_univ_castSucc]; simp [ν', σ']
    have h2 := congrArg π this
    simpa [map_sum, map_mul] using h2

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.jetIndependence_interior (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPsiPositivity.JetMatrixIndependent.{u} p := by
  intro V O _ _ _ Vp χ j hch Jg hJg m g ss hss hind μ hμ
  obtain ⟨⟨τ₀, hlift⟩, hdist⟩ := hch
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetLinearIndependence.essFiniteType_of_chart χ.C
  haveI : (Ideal.span {j (χ.C.equation p)}).IsPrime := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPsiPositivity.span_isPrime_of_distinguished Vp hdist
  haveI : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPsiPositivity.untiltPrime χ j).IsPrime := Ideal.comap_isPrime j _
  by_cases hpP : ((p : ℕ) : χ.S) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPsiPositivity.untiltPrime χ j
  · have hpm : ((p : ℕ) : WittVector p O) ∈ Ideal.span {j (χ.C.equation p)} := by
      have := Ideal.mem_comap.mp hpP
      rwa [map_natCast] at this
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hpm
    have hpd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ((p : ℕ) : WittVector p O) :=
      ⟨0, 1, by simp, isUnit_one, by simp⟩
    have hcu : IsUnit c := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.isUnitOfDistinguishedDvd Vp _ _ c hdist hpd (by rw [← hc, mul_comm])
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetLinearIndependence.linearIndependent_jets Vp χ j hdist τ₀ hlift Jg hJg m g ss hss hind μ hμ ((p : ℕ) : χ.S) c hpP
      (by rw [map_natCast, hc]) (fun hcm => ?_) (fun G hG hD => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetLinearIndependence.exists_mul_sub_mul_prime_mem_sq_of_differential_mem _ p hpP G hG hD)
    exact absurd (Ideal.eq_top_of_isUnit_mem _ hcm hcu) (Ideal.IsPrime.ne_top ‹_›)
  · have hz : ∀ n : ℕ, n ≠ 0 → (n : χ.S) ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPsiPositivity.untiltPrime χ j := by
      intro n hn hnP
      obtain ⟨e, n', hn', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p (Nat.Prime.one_lt (Fact.out)).ne'
      push_cast at hnP
      rcases Ideal.IsPrime.mem_or_mem ‹_› hnP with h1 | h1
      · exact hpP (Ideal.IsPrime.mem_of_pow_mem ‹_› e h1)
      · have := Ideal.mem_comap.mp h1
        rw [map_natCast] at this
        exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetLinearIndependence.natCast_not_mem_span Vp hdist n' hn' this
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetLinearIndependence.linearIndependent_jets Vp χ j hdist τ₀ hlift Jg hJg m g ss hss hind μ hμ 0 0 (Ideal.zero_mem _) (by simp)
      (fun _ => Ideal.zero_mem _) (fun G hG hD => ?_)
    obtain ⟨t, ht, h⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetLinearIndependence.exists_mul_mem_sq_of_differential_mem _ hz G hG hD
    exact ⟨t, ht, 0, by simpa using h⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetLinearIndependence.InteriorIndependence
