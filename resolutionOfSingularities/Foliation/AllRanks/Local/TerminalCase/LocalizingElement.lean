import Foliation.AllRanks.Local.TerminalCase.IntegralClosureDenominators

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open Curves.Local.Derivations Curves.LocalToGlobal StrictHenselianSetting GradedData RuleLists Statement

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {S : StrictHenselianSetting k Ω E}

def IsWeakLocalizingElement {Ξ : Type} [AddCommGroup Ξ] (TS : TerminalSettingData S Ξ) (g : E) : Prop :=
  MemRingOutsidePrime S g ∧ liftedPolynomialRing S ≤ adjoinInverse (normalizationInParams S) g ∧
    (∀ j l, TS.frameLift j l ∈ adjoinInverse S.affineRing g) ∧ (TS.frameLift.det)⁻¹ ∈ adjoinInverse S.affineRing g ∧
    (∀ j, TS.derivBasis j ∈ logDerivations (adjoinInverse (normalizationInParams S) g) (boundaryParamSet S)) ∧
    ∀ c : Fin TS.ρ → E, (∑ j, c j • TS.derivBasis j) ∈ logDerivations (adjoinInverse (normalizationInParams S) g) (boundaryParamSet S) → ∀ j, c j ∈ adjoinInverse (normalizationInParams S) g

theorem derivation_sum_smul_apply {ι : Type*} [Fintype ι] (c : ι → E) (X : ι → Derivation k E E) (z : E) :
    (∑ j, c j • X j) z = ∑ j, c j * X j z := by
  classical
  suffices h : ∀ s : Finset ι, (∑ j ∈ s, c j • X j) z = ∑ j ∈ s, c j * X j z from h _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]; rfl

noncomputable def testValues (S : StrictHenselianSetting k Ω E) (t : Finset E) (Y : Derivation k E E) :
    t ⊕ {i : Fin S.dim // (i : ℕ) < S.numRoots} → E
  | .inl a => Y a
  | .inr i => Y (S.regularParams i) / S.regularParams i

theorem testValues_sum_smul (t : Finset E) {ι : Type*} [Fintype ι] (c : ι → E) (X : ι → Derivation k E E)
    (q : t ⊕ {i : Fin S.dim // (i : ℕ) < S.numRoots}) : testValues S t (∑ j, c j • X j) q = ∑ j, c j * testValues S t (X j) q := by
  rcases q with a | i
  · exact derivation_sum_smul_apply c X a
  · show (∑ j, c j • X j) (S.regularParams i) / S.regularParams i = ∑ j, c j * (X j (S.regularParams i) / S.regularParams i)
    rw [derivation_sum_smul_apply, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => mul_div_assoc _ _ _

theorem isLogDerivation_of_testValues_mem (hG : IsGradedStandard S) {t : Finset E} (ht : Algebra.adjoin k (t : Set E) = normalizationInParams S)
    (Y : Derivation k E E) (h : ∀ q, testValues S t Y q ∈ S.kummerNormalization) : IsLogDerivation S Y := by
  have hS := hG.toIsStandardRings
  have hB : ∀ z ∈ normalizationInParams S, Y z ∈ S.kummerNormalization := fun z hz =>
    derivation_mem_of_mem_adjoin Y S.kummerNormalization (fun x hx => Ash_le_boundaryNormalization hS (ht ▸ Algebra.subset_adjoin hx))
      (fun x hx => h (.inl ⟨x, hx⟩)) (ht ▸ hz)
  refine ⟨fun z hz => ?_, fun i hi => ⟨_, h (.inr ⟨i, hi⟩), ?_⟩⟩
  · obtain ⟨s, hs, hsz⟩ := exists_denominator_of_mem_boundaryNormalization hS hz
    have h1 := hB _ hsz
    have h2 := hB s (A_le_Ash hS (memRingOutsidePrime_mem_A hs))
    have hinv : s⁻¹ ∈ S.kummerNormalization := o_le_oSharp_of_isStdRg hS (memRingOutsidePrime_inv_mem_O hS hs)
    have e : Y z = s⁻¹ * (Y (s * z) - z * Y s) := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      have := memRingOutsidePrime_ne_zero hs
      field_simp
      ring
    rw [e]
    exact S.kummerNormalization.mul_mem hinv (S.kummerNormalization.sub_mem h1 (S.kummerNormalization.mul_mem hz h2))
  · show Y (S.regularParams i) = S.regularParams i * (Y (S.regularParams i) / S.regularParams i)
    rw [mul_div_cancel₀ _ (param_ne_zero_of_isGradedStandard hG i hi)]

variable {Ξ : Type} [AddCommGroup Ξ] {TS : TerminalSettingData S Ξ}

theorem coeff_mem_boundaryNormalization_of_testValues (hT : TS.IsTerminalSettingData) {t : Finset E} (ht : Algebra.adjoin k (t : Set E) = normalizationInParams S) (c : Fin TS.ρ → E)
    (h : ∀ q, ∑ j, c j * testValues S t (TS.derivBasis j) q ∈ normalizationInParams S) : ∀ j, c j ∈ S.kummerNormalization := by
  have hY : IsLogDerivation S (∑ j, c j • TS.derivBasis j) :=
    isLogDerivation_of_testValues_mem hT.isStdG ht _ fun q => by rw [testValues_sum_smul]; exact Ash_le_boundaryNormalization hT.isStdG.toIsStandardRings (h q)
  have hF : (∑ j, c j • TS.derivBasis j) ∈ Statement.RationalCharts.extendedFoliation S.functionField TS.foliation :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hT.derivBasis_mem j).1
  obtain ⟨c', hc', he⟩ := hT.derivBasis_spans _ hF hY
  have h0 : ∑ j, (c j - c' j) • TS.derivBasis j = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [← he, sub_self]
  intro j
  have := hT.derivBasis_linearIndependent _ h0 j
  rw [sub_eq_zero.1 this]; exact hc' j

theorem exists_denominator_of_testValues (hT : TS.IsTerminalSettingData) {t : Finset E} (ht : Algebra.adjoin k (t : Set E) = normalizationInParams S) :
    ∃ s, MemRingOutsidePrime S s ∧ ∀ c : Fin TS.ρ → E, (∀ q, ∑ j, c j * testValues S t (TS.derivBasis j) q ∈ normalizationInParams S) → ∀ j, s * c j ∈ normalizationInParams S := by
  classical
  have hS := hT.isStdG.toIsStandardRings
  haveI := Ash_isNoetherianRing hT.isStdG
  let ι := t ⊕ {i : Fin S.dim // (i : ℕ) < S.numRoots}
  let φ : (Fin TS.ρ → E) →ₗ[normalizationInParams S] (ι → E) :=
    { toFun := fun c q => ∑ j, c j * testValues S t (TS.derivBasis j) q
      map_add' := fun c d => by funext q; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun b c => by
        funext q
        simp only [Pi.smul_apply, RingHom.id_apply, Subalgebra.smul_def, smul_eq_mul, Finset.mul_sum, mul_assoc] }
  have hφ : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hY : (∑ j, c j • TS.derivBasis j) = 0 := by
      refine derivation_eq_zero_of_forall_mem_A hS _ fun a ha => ?_
      have hz : a ∈ Algebra.adjoin k (t : Set E) := ht ▸ A_le_Ash hS ha
      have h0 : ∀ x ∈ (t : Set E), (∑ j, c j • TS.derivBasis j) x = 0 := fun x hx => by
        have := congrFun hc (.inl ⟨x, hx⟩)
        rw [derivation_sum_smul_apply]; exact this
      clear ha
      induction hz using Algebra.adjoin_induction with
      | mem x hx => exact h0 x hx
      | algebraMap r => exact Derivation.map_algebraMap _ r
      | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
      | mul x y _ _ hx hy => rw [Derivation.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
    exact funext (hT.derivBasis_linearIndependent c hY)
  let ψ : (ι → normalizationInParams S) →ₗ[normalizationInParams S] (ι → E) :=
    { toFun := fun v q => (v q : E)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let N : Submodule (normalizationInParams S) (Fin TS.ρ → E) := (LinearMap.range ψ).comap φ
  have hN : ∀ c, c ∈ N ↔ ∀ q, ∑ j, c j * testValues S t (TS.derivBasis j) q ∈ normalizationInParams S := by
    intro c
    constructor
    · rintro ⟨v, hv⟩ q
      have e : ((v q : normalizationInParams S) : E) = ∑ j, c j * testValues S t (TS.derivBasis j) q := congrFun hv q
      rw [← e]; exact (v q).2
    · intro h
      exact ⟨fun q => ⟨_, h q⟩, rfl⟩
  have hfg : N.FG := by
    refine Submodule.fg_of_fg_map_injective φ hφ ?_
    have hr : (LinearMap.range ψ).FG := by
      rw [← Submodule.map_top]; exact Module.Finite.fg_top.map ψ
    exact Submodule.FG.of_le hr (Submodule.map_comap_le _ _)
  obtain ⟨G, hGN⟩ := hfg
  obtain ⟨s, hs, hsG⟩ := exists_common_denominator hS (normalizationInParams S) (A_le_Ash hS) (fun p : G × Fin TS.ρ => (p.1 : Fin TS.ρ → E) p.2)
    (fun p => exists_denominator_of_mem_boundaryNormalization hS (coeff_mem_boundaryNormalization_of_testValues hT ht _ ((hN _).1 (hGN ▸ Submodule.subset_span p.1.2)) p.2))
  refine ⟨s, hs, fun c hc => ?_⟩
  have hcN : c ∈ Submodule.span (normalizationInParams S) (G : Set (Fin TS.ρ → E)) := hGN ▸ (hN c).2 hc
  clear hc
  induction hcN using Submodule.span_induction with
  | mem x hx => exact fun j => hsG (⟨x, hx⟩, j)
  | zero => intro j; simp
  | add x y _ _ hx hy => intro j; rw [Pi.add_apply, mul_add]; exact (normalizationInParams S).add_mem (hx j) (hy j)
  | smul b x _ hx =>
    intro j
    have e : s * (b • x) j = (b : E) * (s * x j) := by
      rw [Pi.smul_apply, Subalgebra.smul_def, smul_eq_mul]; ring
    rw [e]; exact (normalizationInParams S).mul_mem b.2 (hx j)

theorem exists_isWeakLocalizingElement (hT : TS.IsTerminalSettingData) : ∃ g : E, IsWeakLocalizingElement TS g := by
  classical
  have hG := hT.isStdG
  have hS := hG.toIsStandardRings
  have hOO := o_le_oSharp_of_isStdRg hS
  obtain ⟨t, ht⟩ := Ash_fg hG
  have htst : ∀ j q, testValues S t (TS.derivBasis j) q ∈ S.kummerNormalization := by
    intro j q
    rcases q with a | i
    · exact (hT.derivBasis_mem j).2.1 _ (Ash_le_boundaryNormalization hS (ht ▸ Algebra.subset_adjoin a.2))
    · obtain ⟨w, hw, he⟩ := (hT.derivBasis_mem j).2.2 i.1 i.2
      show TS.derivBasis j (S.regularParams i) / S.regularParams i ∈ _
      rw [he, mul_div_cancel_left₀ _ (param_ne_zero_of_isGradedStandard hG i.1 i.2)]; exact hw
  obtain ⟨s1, hs1, h1⟩ := exists_common_denominator hS (normalizationInParams S) (A_le_Ash hS)
    (fun p : Fin TS.ρ × (t ⊕ {i : Fin S.dim // (i : ℕ) < S.numRoots}) => testValues S t (TS.derivBasis p.1) p.2)
    (fun p => exists_denominator_of_mem_boundaryNormalization hS (htst p.1 p.2))
  obtain ⟨s2, hs2, h2⟩ := exists_common_denominator hS (normalizationInParams S) (A_le_Ash hS)
    (fun p : (S.CoordIndex ⊕ S.CoordIndex) ⊕ Fin S.dim => Sum.elim (Sum.elim S.residueCoordLift fun p => (S.residueCoordLift p)⁻¹) S.regularParams p)
    (fun p => by
      rcases p with (p | p) | i
      · exact exists_denominator_of_mem_boundaryNormalization hS (hOO (residueCoordLift_mem_O_and_inv hS p).1)
      · exact exists_denominator_of_mem_boundaryNormalization hS (hOO (residueCoordLift_mem_O_and_inv hS p).2)
      · exact exists_denominator_of_mem_boundaryNormalization hS (hS.regularParams_mem i))
  obtain ⟨s3, hs3, h3⟩ := exists_common_denominator hS S.affineRing le_rfl
    (fun p : Option (Fin TS.ρ × Fin TS.ρ) => p.elim (TS.frameLift.det)⁻¹ fun q => TS.frameLift q.1 q.2)
    (fun p => by
      rcases p with _ | q
      · exact exists_denominator_of_mem_O hS hT.frameLift_det_inv_mem.2
      · exact exists_denominator_of_mem_O hS (hT.frameLift_ev q.1 q.2).1)
  obtain ⟨s4, hs4, h4⟩ := exists_denominator_of_testValues hT ht
  have hg : MemRingOutsidePrime S (s1 * s2 * s3 * s4) := memRingOutsidePrime_mul hS (memRingOutsidePrime_mul hS (memRingOutsidePrime_mul hS hs1 hs2) hs3) hs4
  set g := s1 * s2 * s3 * s4 with hgdef
  have hg0 : g ≠ 0 := memRingOutsidePrime_ne_zero hg
  have hA := fun {s : E} (hs : MemRingOutsidePrime S s) => memRingOutsidePrime_mem_A hs
  have hB := fun {s : E} (hs : MemRingOutsidePrime S s) => A_le_Ash hS (memRingOutsidePrime_mem_A hs)
  have m1 : ∀ {z : E}, s1 * z ∈ normalizationInParams S → z ∈ adjoinInverse (normalizationInParams S) g := fun hz =>
    mem_adjoinInverse_of _ (t := s2 * s3 * s4) (by rw [hgdef]; ring) hg0
      (hB (memRingOutsidePrime_mul hS (memRingOutsidePrime_mul hS hs2 hs3) hs4)) hz
  have m2 : ∀ {z : E}, s2 * z ∈ normalizationInParams S → z ∈ adjoinInverse (normalizationInParams S) g := fun hz =>
    mem_adjoinInverse_of _ (t := s1 * s3 * s4) (by rw [hgdef]; ring) hg0
      (hB (memRingOutsidePrime_mul hS (memRingOutsidePrime_mul hS hs1 hs3) hs4)) hz
  have m3 : ∀ {z : E}, s3 * z ∈ S.affineRing → z ∈ adjoinInverse S.affineRing g := fun hz =>
    mem_adjoinInverse_of _ (t := s1 * s2 * s4) (by rw [hgdef]; ring) hg0
      (hA (memRingOutsidePrime_mul hS (memRingOutsidePrime_mul hS hs1 hs2) hs4)) hz
  have m4 : ∀ {z : E}, s4 * z ∈ normalizationInParams S → z ∈ adjoinInverse (normalizationInParams S) g := fun hz =>
    mem_adjoinInverse_of _ (t := s1 * s2 * s3) (by rw [hgdef]; ring) hg0
      (hB (memRingOutsidePrime_mul hS (memRingOutsidePrime_mul hS hs1 hs2) hs3)) hz
  refine ⟨g, hg, ?_, fun j l => m3 (h3 (some (j, l))), m3 (h3 none), fun j => ⟨?_, ?_⟩, fun c hc j => ?_⟩
  · refine Algebra.adjoin_le ?_
    rintro x ((((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨p, rfl⟩) | ⟨i, rfl⟩)
    · exact m2 (h2 (.inl (.inl (.inl i))))
    · exact m2 (h2 (.inl (.inr (.inl i))))
    · exact m2 (h2 (.inl (.inl (.inr (.inl i)))))
    · exact m2 (h2 (.inl (.inl (.inr (.inr p)))))
    · exact m2 (h2 (.inr i))
  · have hXB : ∀ z ∈ normalizationInParams S, TS.derivBasis j z ∈ adjoinInverse (normalizationInParams S) g := fun z hz =>
      derivation_mem_of_mem_adjoin _ _ (fun x hx => le_adjoinInverse _ _ (ht ▸ Algebra.subset_adjoin hx))
        (fun x hx => m1 (h1 (j, .inl ⟨x, hx⟩))) (ht ▸ hz)
    intro z hz
    refine derivation_mem_of_mem_adjoin _ _ (fun x hx => Algebra.subset_adjoin hx) (fun x hx => ?_) hz
    rcases hx with hx | hx
    · exact hXB x hx
    · rw [Set.mem_singleton_iff.1 hx, Derivation.leibniz_inv, smul_eq_mul]
      exact (adjoinInverse (normalizationInParams S) g).mul_mem
        ((adjoinInverse (normalizationInParams S) g).neg_mem ((adjoinInverse (normalizationInParams S) g).pow_mem (inv_mem_adjoinInverse _ _) 2)) (hXB g (hB hg))
  · rintro x ⟨i, hi, rfl⟩
    refine ⟨_, m1 (h1 (j, .inr ⟨i, hi⟩)), ?_⟩
    show TS.derivBasis j (S.regularParams i) = S.regularParams i * (TS.derivBasis j (S.regularParams i) / S.regularParams i)
    rw [mul_div_cancel₀ _ (param_ne_zero_of_isGradedStandard hG i hi)]
  · have hq : ∀ q, ∃ M : ℕ, g ^ M * ∑ j, c j * testValues S t (TS.derivBasis j) q ∈ normalizationInParams S := by
      intro q
      refine exists_pow_mul_mem_of_mem_adjoinInverse _ (hB hg) hg0 ?_
      rw [← testValues_sum_smul]
      rcases q with a | i
      · exact hc.1 _ (le_adjoinInverse _ _ (ht ▸ Algebra.subset_adjoin a.2))
      · obtain ⟨w, hw, he⟩ := hc.2 _ ⟨i.1, i.2, rfl⟩
        show (∑ j, c j • TS.derivBasis j) (S.regularParams i) / S.regularParams i ∈ _
        rw [he, mul_div_cancel_left₀ _ (param_ne_zero_of_isGradedStandard hG i.1 i.2)]; exact hw
    choose M hM using hq
    let M0 := Finset.univ.sup M
    have h5 : ∀ q, ∑ j, (g ^ M0 * c j) * testValues S t (TS.derivBasis j) q ∈ normalizationInParams S := by
      intro q
      have hle : M q ≤ M0 := Finset.le_sup (Finset.mem_univ q)
      have e : ∑ j, (g ^ M0 * c j) * testValues S t (TS.derivBasis j) q =
          g ^ (M0 - M q) * (g ^ M q * ∑ j, c j * testValues S t (TS.derivBasis j) q) := by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
      rw [e]; exact (normalizationInParams S).mul_mem ((normalizationInParams S).pow_mem (hB hg) _) (hM q)
    have h6 := m4 (h4 _ h5 j)
    have e : c j = (g⁻¹) ^ M0 * (g ^ M0 * c j) := by
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hg0, one_pow, one_mul]
    rw [e]
    exact (adjoinInverse (normalizationInParams S) g).mul_mem ((adjoinInverse (normalizationInParams S) g).pow_mem (inv_mem_adjoinInverse _ _) _) h6

end Foliation.AllRanks.Local.TerminalCase
