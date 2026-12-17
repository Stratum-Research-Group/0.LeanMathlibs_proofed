import LargeCharacteristic.Descent.GenericData
import LargeCharacteristic.Descent.GenericGr
import LargeCharacteristic.Descent.GenericSpreadParts
import LargeCharacteristic.Descent.Lift

noncomputable section

namespace LargeCharacteristic

namespace Descent

namespace GenericData

open IsLocalRing

universe u

variable {k : Type u} [Field k] {d : ℕ} {p : ℕ} [Fact p.Prime] [CharP k p]
  {B : Type u} [CommRing B] [IsNoetherianRing B] [Algebra k B] (D : GenericData B)

theorem finite_gr : letI := D.grAlgebra; Module.Finite D.polyRing D.gr := by
  exact D.genericGr_finite

theorem exists_isGrCharSystem [D.P.IsPrime] (hA : IsIntegrallyClosed D.A) (hpos : 0 < D.rank) :
    ∃ (hfin : letI := D.grAlgebra; Module.Finite D.polyRing D.gr)
      (F : MonicSystem D.polyRing (Fin D.m)), D.IsGrCharSystem hfin F := by
  exact D.genericGr_exists_isGrCharSystem hA hpos

end GenericData

universe u

variable {k : Type u} [Field k] {d : ℕ} {p : ℕ} [Fact p.Prime] [CharP k p]
  {B : Type u} [CommRing B] [IsNoetherianRing B] [Algebra k B]

theorem exists_genericData (g : Gauge (d + 2)) (hg : g.Good p) (hB : Algebra.FiniteType k B)
    (q : Ideal B) [q.IsPrime] (hq : EFTLocal k d (Localization.AtPrime q))
    (hdesc : DescentAt g (Localization.AtPrime q)) :
    ∃ (s : B) (hs : s ∉ q) (D : GenericData (Localization.Away s)),
      IsDomain (Localization.Away s) ∧ D.P.IsPrime ∧ D.P.height = D.e ∧
      D.P ≤ q.map (algebraMap B (Localization.Away s)) ∧
      D.μ = mu (Localization.AtPrime q) ∧ IsIntegrallyClosed D.A ∧
      (∃ (ι : Type u) (b : ι → D.A) (Z : Set ι), IsPBasis p b ∧ Z.Finite ∧
        (q.map (algebraMap B (Localization.Away s))).map (Ideal.Quotient.mk D.P) =
          Ideal.span (b '' Z) ∧
        IsPBasis p fun i : (Zᶜ : Set ι) => Ideal.Quotient.mk (Ideal.span (b '' Z)) (b i)) ∧
      ∃ (f : ℕ) (u : Fin f → Localization.AtPrime q),
        IsInvariantLift (mu (Localization.AtPrime q)) (ideal g (Localization.AtPrime q))
          (centre g (Localization.AtPrime q))
          (fun i => IsLocalization.Away.lift s
            (IsLocalization.map_units (Localization.AtPrime q) (⟨s, hs⟩ : q.primeCompl)) (D.x i))
          (fun j => IsLocalization.Away.lift s
            (IsLocalization.map_units (Localization.AtPrime q) (⟨s, hs⟩ : q.primeCompl)) (D.Y j))
          u (fun j => (D.n j : ℚ) / D.N) := by
  classical
  haveI := hB
  haveI : IsDomain (Localization.AtPrime q) := hq.isDomain
  haveI : Algebra.EssFiniteType k (Localization.AtPrime q) := hq.essFiniteType
  haveI hcP : (centre g (Localization.AtPrime q)).IsPrime := hdesc.centre_isPrime
  obtain ⟨m, e, f, x0, Y0, u0, w, hL⟩ := exists_lift g hg hq hdesc
  obtain ⟨hht, hreg⟩ := genericSpread_height_centre k hL
  have hw := hL.1
  have hc := hL.2.2.2.2.2.1
  have hrel := hL.2.2.2.2.2.2
  obtain ⟨N, n, hN, hn0, hnN, hnw⟩ := genericSpread_common_den w hw
  choose cc hcc hccrel using hrel
  have hexp : ∀ (i : Fin m) (l : ℕ), ∃ (nn : ℕ) (fc : Fin nn → Localization.AtPrime q)
      (bc : Fin nn → (Fin e →₀ ℕ)), 1 ≤ l → l ≤ mu (Localization.AtPrime q) →
        (∀ t, (l : ℝ) ≤ ∑ j, (bc t j : ℝ) * (w j : ℝ)) ∧
          ∑ t, fc t * ∏ j, Y0 j ^ bc t j = cc i l := by
    intro i l
    by_cases hl : 1 ≤ l ∧ l ≤ mu (Localization.AtPrime q)
    · obtain ⟨nn, fc, gc, hsum⟩ := Submodule.mem_span_set'.mp (hcc i l hl.1 hl.2)
      choose bc hbc using fun t => (gc t).2
      refine ⟨nn, fc, bc, fun _ _ => ⟨fun t => (hbc t).1, ?_⟩⟩
      rw [← hsum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [smul_eq_mul, (hbc t).2]
    · exact ⟨0, Fin.elim0, Fin.elim0, fun h1 h2 => absurd ⟨h1, h2⟩ hl⟩
  choose nn fc bc hbc using hexp
  obtain ⟨G, hG⟩ := Ideal.fg_of_isNoetherianRing
    ((centre g (Localization.AtPrime q)).comap (algebraMap B (Localization.AtPrime q)))
  have hcoef : ∀ γ : B, ∃ a : Fin m ⊕ Fin e → Localization.AtPrime q, γ ∈ G →
      ∑ i, a i * Sum.elim x0 Y0 i = algebraMap B _ γ := by
    intro γ
    by_cases hγ : γ ∈ G
    · have h1 : algebraMap B (Localization.AtPrime q) γ ∈ centre g (Localization.AtPrime q) := by
        have : γ ∈ (centre g (Localization.AtPrime q)).comap (algebraMap B (Localization.AtPrime q)) :=
          hG ▸ Ideal.subset_span hγ
        exact this
      rw [hc, ← Set.Sum.elim_range] at h1
      obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp h1
      exact ⟨a, fun _ => by simpa only [smul_eq_mul] using ha⟩
    · exact ⟨0, fun h => absurd h hγ⟩
  choose a ha using hcoef
  set S : Set (Localization.AtPrime q) := Set.range x0 ∪ Set.range Y0 ∪
    (⋃ (i : Fin m) (l : Fin (mu (Localization.AtPrime q) + 1)), Set.range (fc i l)) ∪
    (⋃ γ ∈ (G : Set B), Set.range (a γ)) with hS
  have hSfin : S.Finite := by
    refine (((Set.finite_range _).union (Set.finite_range _)).union ?_).union ?_
    · exact Set.finite_iUnion fun i => Set.finite_iUnion fun l => Set.finite_range _
    · exact G.finite_toSet.biUnion fun γ _ => Set.finite_range _
  have hx0S : ∀ i, x0 i ∈ S := fun i => Or.inl (Or.inl (Or.inl ⟨i, rfl⟩))
  have hY0S : ∀ j, Y0 j ∈ S := fun j => Or.inl (Or.inl (Or.inr ⟨j, rfl⟩))
  have hfcS : ∀ i l t, l ≤ mu (Localization.AtPrime q) → fc i l t ∈ S := fun i l t hl =>
    Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨i, ⟨l, by omega⟩, t, rfl⟩))
  have haS : ∀ γ ∈ G, ∀ i, a γ i ∈ S := fun γ hγ i =>
    Or.inr (Set.mem_iUnion₂.mpr ⟨γ, hγ, i, rfl⟩)
  obtain ⟨s₁, hs₁q, hs₁⟩ := genericSpread_exists_away q S hSfin
  have hcne : centre g (Localization.AtPrime q) ≠ ⊤ := Ideal.IsPrime.ne_top hcP
  have hQ₀q : (centre g (Localization.AtPrime q)).comap (algebraMap B (Localization.AtPrime q)) ≤ q :=
    fun x hx => (IsLocalization.AtPrime.to_map_mem_maximal_iff _ q x).mp (IsLocalRing.le_maximalIdeal hcne hx)
  have hmapQ : ((centre g (Localization.AtPrime q)).comap
      (algebraMap B (Localization.AtPrime q))).map (algebraMap B (Localization.AtPrime q)) =
      centre g (Localization.AtPrime q) :=
    IsLocalization.map_under q.primeCompl _ _
  have hreg' : IsRegularLocalRing (Localization.AtPrime q ⧸ ((centre g (Localization.AtPrime q)).comap
      (algebraMap B (Localization.AtPrime q))).map (algebraMap B (Localization.AtPrime q))) := by
    rw [hmapQ]; exact hreg
  obtain ⟨γ₀, hγ₀q, hPBs⟩ := genericSpread_pBasis k q _ hQ₀q
    (genericSpread_isRegularLocalRing q _ hQ₀q hreg')
  have hs : s₁ * γ₀ ∉ q := fun h => (Ideal.IsPrime.mem_or_mem ‹_› h).elim hs₁q hγ₀q
  obtain ⟨hinj, hrange⟩ := hs₁ (s₁ * γ₀) hs (dvd_mul_right s₁ γ₀)
  have hrange' : ∀ o ∈ S, ∃ z, genericSpreadMap q (s₁ * γ₀) hs z = o := fun o ho => hrange ho
  choose! pre hpre using hrange'
  have hwr : ∀ j, ((n j : ℝ) / N) = (w j : ℝ) := by
    intro j; rw [← hnw j]; push_cast; rfl
  have hcmem : ∀ i l, 1 ≤ l → l ≤ mu (Localization.AtPrime q) →
      (∑ t, pre (fc i l t) * ∏ j, pre (Y0 j) ^ bc i l t j) ∈
        weightedMonomialIdeal (fun j => pre (Y0 j)) (fun j => (n j : ℝ) / N) l := by
    intro i l h1 h2
    refine Ideal.sum_mem _ fun t _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨bc i l t, ?_, rfl⟩)
    simp only [hwr]
    exact (hbc i l h1 h2).1 t
  have hφc : ∀ i l, 1 ≤ l → l ≤ mu (Localization.AtPrime q) →
      genericSpreadMap q (s₁ * γ₀) hs (∑ t, pre (fc i l t) * ∏ j, pre (Y0 j) ^ bc i l t j) = cc i l := by
    intro i l h1 h2
    rw [← (hbc i l h1 h2).2, map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_mul, map_prod, hpre _ (hfcS i l t h2)]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [map_pow, hpre _ (hY0S j)]
  have hrelD : ∀ i, pre (x0 i) ^ mu (Localization.AtPrime q) + ∑ l ∈ Finset.Icc 1 (mu (Localization.AtPrime q)),
      (∑ t, pre (fc i l t) * ∏ j, pre (Y0 j) ^ bc i l t j) *
        pre (x0 i) ^ (mu (Localization.AtPrime q) - l) = 0 := by
    intro i
    apply hinj
    rw [map_zero, map_add, map_pow, hpre _ (hx0S i), map_sum, ← hccrel i]
    congr 1
    refine Finset.sum_congr rfl fun l hl => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hl
    rw [map_mul, map_pow, hpre _ (hx0S i), hφc i l h1 h2]
  let D : GenericData (Localization.Away (s₁ * γ₀)) :=
    { μ := mu (Localization.AtPrime q)
      m := m
      e := e
      x := fun i => pre (x0 i)
      Y := fun j => pre (Y0 j)
      N := N
      n := n
      N_pos := hN
      n_pos := hn0
      n_le := hnN
      c := fun i l => ∑ t, pre (fc i l t) * ∏ j, pre (Y0 j) ^ bc i l t j
      c_mem := hcmem
      relation := hrelD }
  have hv : (fun i => genericSpreadMap q (s₁ * γ₀) hs
      (Sum.elim (fun i => pre (x0 i)) (fun j => pre (Y0 j)) i)) = Sum.elim x0 Y0 := by
    funext i
    cases i with
    | inl i => exact hpre _ (hx0S i)
    | inr j => exact hpre _ (hY0S j)
  have hDP : D.P = (centre g (Localization.AtPrime q)).comap (genericSpreadMap q (s₁ * γ₀) hs) := by
    change Ideal.span (Set.range (fun i => pre (x0 i)) ∪ Set.range (fun j => pre (Y0 j))) = _
    rw [← Set.Sum.elim_range]
    refine genericSpread_span_eq_comap q (s₁ * γ₀) hs hinj
      (Sum.elim (fun i => pre (x0 i)) (fun j => pre (Y0 j))) _ ?_ G hG a ?_ ?_
    · rw [hc, ← Set.Sum.elim_range, hv]
    · intro γ hγ
      rw [← ha γ hγ]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← congrFun hv i]
    · intro γ hγ i
      exact ⟨pre (a γ i), hpre _ (haS γ hγ i)⟩
  haveI hDPprime : D.P.IsPrime := by rw [hDP]; infer_instance
  have hDPQ : D.P = ((centre g (Localization.AtPrime q)).comap
      (algebraMap B (Localization.AtPrime q))).map (algebraMap B (Localization.Away (s₁ * γ₀))) := by
    rw [hDP]
    conv_lhs => rw [← IsLocalization.map_under (Submonoid.powers (s₁ * γ₀))
      (Localization.Away (s₁ * γ₀)) ((centre g (Localization.AtPrime q)).comap
        (genericSpreadMap q (s₁ * γ₀) hs))]
    rw [Ideal.under, Ideal.comap_comap, genericSpreadMap_comp]
  obtain ⟨hic, hpb⟩ := hPBs (s₁ * γ₀) (dvd_mul_left γ₀ s₁) hs D.P hDPQ
  refine ⟨s₁ * γ₀, hs, D, hinj.isDomain _, hDPprime, ?_, ?_, rfl, hic, hpb, f, u0, ?_⟩
  · rw [hDP, genericSpread_height_comap, hht]
  · rw [hDP]; exact genericSpread_comap_le_map q (s₁ * γ₀) hs _ hcne
  · have hx : (fun i => genericSpreadMap q (s₁ * γ₀) hs (D.x i)) = x0 :=
      funext fun i => hpre _ (hx0S i)
    have hY : (fun j => genericSpreadMap q (s₁ * γ₀) hs (D.Y j)) = Y0 :=
      funext fun j => hpre _ (hY0S j)
    have hwq : (fun j => (D.n j : ℚ) / D.N) = w := funext hnw
    change IsInvariantLift _ _ _ (fun i => genericSpreadMap q (s₁ * γ₀) hs (D.x i))
      (fun j => genericSpreadMap q (s₁ * γ₀) hs (D.Y j)) u0 (fun j => (D.n j : ℚ) / D.N)
    rw [hx, hY, hwq]
    exact hL

namespace GenericData

end GenericData

end Descent

end LargeCharacteristic

end
