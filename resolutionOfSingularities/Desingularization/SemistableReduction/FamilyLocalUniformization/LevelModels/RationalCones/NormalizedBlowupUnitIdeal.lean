import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.CommonLevelStrata
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.StratumIdeal
open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
universe u

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem subalgebra_le_of_mem_spec {A R : Subalgebra g.vE.integer K} (h : R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A) : A ≤ R := by
  obtain ⟨q, -, rfl⟩ := h
  exact fun x hx => Algebra.subset_adjoin (Or.inl hx)

theorem mem_localizationAt_of_isIntegral (A : Subalgebra g.vE.integer K) (hA : ∀ x : K, IsIntegral A x → x ∈ A) (q : Ideal A) (hq : q.IsPrime) (x : K)
    (hx : IsIntegral (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A q) x) : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A q := by
  classical
  set R := Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A q with hR
  have hAR : A ≤ R := fun a ha => Algebra.subset_adjoin (Or.inl ha)
  obtain ⟨P, hmon, hroot⟩ := hx
  have hden : ∀ T : Finset ℕ, ∃ s : A, s ∉ q ∧ ∀ i ∈ T, ((s : K) * (P.coeff i : K)) ∈ A := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨1, hq.ne_top ∘ (Ideal.eq_top_iff_one q).2, fun i hi => absurd hi (Finset.notMem_empty i)⟩
    | insert j T _ ih =>
      obtain ⟨s, hs, hall⟩ := ih
      obtain ⟨a, t, ht, hat⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_eq_div_of_mem_integer_localizationAt A q hq (P.coeff j).2
      have ht0 : (t : K) ≠ 0 := fun h => ht (by
        have : t = 0 := Subtype.ext h
        rw [this]; exact q.zero_mem)
      refine ⟨s * t, fun h => (hq.mem_or_mem h).elim hs ht, fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · have : ((s * t : A) : K) * (P.coeff i : K) = (s : K) * (a : K) := by
          rw [hat]; push_cast; field_simp
        rw [this]; exact A.mul_mem s.2 a.2
      · have : ((s * t : A) : K) * (P.coeff i : K) = (t : K) * ((s : K) * (P.coeff i : K)) := by push_cast; ring
        rw [this]; exact A.mul_mem t.2 (hall i hi)
  obtain ⟨s, hs, hall⟩ := hden (Finset.range P.natDegree)
  have hs0 : (s : K) ≠ 0 := fun h => hs (by
    have : s = 0 := Subtype.ext h
    rw [this]; exact q.zero_mem)
  let sR : R := ⟨(s : K), hAR s.2⟩
  let ι : A →+* R := (Subalgebra.inclusion hAR).toRingHom
  have hlift : Polynomial.scaleRoots P sR ∈ Polynomial.lifts ι := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    rw [Polynomial.coeff_scaleRoots]
    rcases lt_trichotomy i P.natDegree with hi | hi | hi
    · obtain ⟨k, hk⟩ : ∃ k, P.natDegree - i = k + 1 := ⟨P.natDegree - i - 1, by omega⟩
      refine ⟨⟨_, A.mul_mem (hall i (Finset.mem_range.2 hi)) (A.pow_mem s.2 k)⟩, ?_⟩
      apply Subtype.ext
      show (s : K) * (P.coeff i : K) * (s : K) ^ k = ((P.coeff i * sR ^ (P.natDegree - i) : R) : K)
      rw [hk]; push_cast; ring
    · refine ⟨1, ?_⟩
      rw [hi, Nat.sub_self, pow_zero, mul_one, Polynomial.coeff_natDegree, hmon.leadingCoeff, map_one]
    · refine ⟨0, ?_⟩
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi, zero_mul, map_zero]
  obtain ⟨Q, hQmap, -, hQmon⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift ((Polynomial.monic_scaleRoots_iff sR).2 hmon)
  have hroot' : Polynomial.eval₂ (algebraMap R K) (algebraMap R K sR * x) (Polynomial.scaleRoots P sR) = 0 :=
    Polynomial.scaleRoots_eval₂_eq_zero (algebraMap R K) hroot
  have hint : IsIntegral A ((s : K) * x) := by
    refine ⟨Q, hQmon, ?_⟩
    rw [← hQmap, Polynomial.eval₂_map] at hroot'
    exact hroot'
  have hy := hA _ hint
  have hsinv : (s : K)⁻¹ ∈ R := Algebra.subset_adjoin (Or.inr ⟨s, hs, rfl⟩)
  have : x = (s : K)⁻¹ * ((s : K) * x) := by field_simp
  rw [this]; exact R.mul_mem hsinv (hAR hy)

theorem normalizedBlowup_unitIdeal_eq_self_of_hasLogCoordinates (V : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) (hV : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety V) (hG : ∀ R ∈ V, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g K) R) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup V (fun R => (R : Set K)) = V := by
  classical
  have hnorm : ∀ R ∈ V, ∀ x : K, IsIntegral R x → x ∈ R := by
    intro R hR x hx
    obtain ⟨⟨sA, -, -, hch, hVeq⟩, -⟩ := hV
    rw [hVeq] at hR
    obtain ⟨A, hA, q, hq, rfl⟩ := Set.mem_iUnion₂.1 hR
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_localizationAt_of_isIntegral A (hch A hA).2.2 q hq x hx
  have hD : ∀ R ∈ V, ∀ j : K, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R j →
      Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (Algebra.adjoin g.vE.integer ((R : Set K) ∪ (fun f => f / j) '' (R : Set K))) = R := by
    intro R hR j hj
    have h1 : Algebra.adjoin g.vE.integer ((R : Set K) ∪ (fun f => f / j) '' (R : Set K)) = R := by
      apply le_antisymm
      · apply Algebra.adjoin_le
        rintro x (hx | ⟨f, hf, rfl⟩)
        · exact hx
        · show f / j ∈ R
          rw [div_eq_mul_inv]; exact R.mul_mem hf hj.2.2
      · exact fun x hx => Algebra.subset_adjoin (Or.inl hx)
    rw [h1]
    apply le_antisymm
    · exact Algebra.adjoin_le fun x hx => hnorm R hR x hx
    · exact fun x hx => Algebra.subset_adjoin (isIntegral_algebraMap (R := R) (A := K) (x := (⟨x, hx⟩ : R)))
  ext R'
  constructor
  · rintro ⟨R, hR, j, hj, hj0, A, hA, hR'A, hdom⟩
    have hAR' : A ≤ R' := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.subalgebra_le_of_mem_spec hR'A
    have hjinv : j⁻¹ ∈ R' := by
      apply hAR'
      rw [hA]
      refine Algebra.subset_adjoin (isIntegral_algebraMap (R := Algebra.adjoin g.vE.integer ((R : Set K) ∪ (fun f => f / j) '' (R : Set K)))
        (A := K) (x := ⟨j⁻¹, Algebra.subset_adjoin (Or.inr ⟨1, R.one_mem, by simp⟩)⟩))
    have hjU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R j := by
      by_contra hn
      exact (hdom.2 ⟨hj, hn⟩).2 ⟨hdom.1 hj, hj0, hjinv⟩
    rw [hD R hR j hjU] at hA
    subst hA
    obtain ⟨q, -, rfl⟩ := hR'A
    have : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A q = A := by
      apply le_antisymm
      · apply Algebra.adjoin_le
        rintro x (hx | ⟨b, hb, rfl⟩)
        · exact hx
        · by_cases hb0 : (b : K) = 0
          · rw [hb0, inv_zero]; exact A.zero_mem
          · have hbU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn A (b : K) := by
              by_contra hn
              have h1 := hdom.2 ⟨b.2, hn⟩
              exact h1.2 ⟨h1.1, hb0, Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)⟩
            exact hbU.2.2
      · exact hdom.1
    rw [this]; exact hR
  · intro hR'
    obtain ⟨C⟩ := hG R' hR'
    have hone : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R' (1 : K) := ⟨R'.one_mem, one_ne_zero, by simpa using R'.one_mem⟩
    refine ⟨R', hR', 1, R'.one_mem, one_ne_zero, _, rfl, ?_, le_rfl, fun _ h => h⟩
    rw [hD R' hR' 1 hone]
    obtain ⟨M, hM⟩ : ∃ M : Submodule R' K, (M : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R' := ⟨_, C.maxl.symm⟩
    let q : Ideal R' :=
      { carrier := {x | (x : K) ∈ M}
        add_mem' := fun {a b} ha hb => M.add_mem ha hb
        zero_mem' := M.zero_mem
        smul_mem' := fun c x hx => by
          have := M.smul_mem c hx
          rwa [Subalgebra.smul_def] at this }
    have hqmem : ∀ x : R', x ∈ q ↔ (x : K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R' := fun x => by rw [← hM]; rfl
    have hqp : q.IsPrime := by
      refine ⟨fun h => ?_, fun {x y} hxy => ?_⟩
      · have : (1 : R') ∈ q := by rw [h]; exact Submodule.mem_top
        exact ((hqmem 1).1 this).2 hone
      · by_contra hno
        push_neg at hno
        have hx : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R' (x : K) := by
          by_contra hn; exact hno.1 ((hqmem x).2 ⟨x.2, hn⟩)
        have hy : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R' (y : K) := by
          by_contra hn; exact hno.2 ((hqmem y).2 ⟨y.2, hn⟩)
        exact ((hqmem _).1 hxy).2 (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_mul hx hy)
    refine ⟨q, hqp, ?_⟩
    apply le_antisymm
    · exact fun x hx => Algebra.subset_adjoin (Or.inl hx)
    · apply Algebra.adjoin_le
      rintro x (hx | ⟨b, hb, rfl⟩)
      · exact hx
      · have hbU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R' (b : K) := by
          by_contra hn; exact hb ((hqmem b).2 ⟨b.2, hn⟩)
        exact hbU.2.2
end

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
