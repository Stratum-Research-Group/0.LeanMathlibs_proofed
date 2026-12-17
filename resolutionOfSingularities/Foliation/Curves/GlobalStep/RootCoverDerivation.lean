import Foliation.Curves.GlobalStep.JoinInequalityHypotheses
import Foliation.Curves.GlobalStep.KummerCoverDerivation

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep

universe u

theorem rootCoverDerivationStable_of_isChart {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] {D : Derivation k K K}
    {X W V : Model k K} (hX : HasCoherentNonGoodLocus D X) (hW : IsPrincipalizingBlowupModel D X W) (hV : IsPreGood D X W V) {A : Subalgebra k K}
    (hA : IsAffineChart A) (hAV : spec A ⊆ V) {l : K}
    (hl : ∀ R ∈ spec A, ∀ R₀ ∈ X, Dominates R R₀ → IsLocalGeneratorAt k D R₀ l) {m : ℕ} (hm : 0 < m) {G : K}
    (hG : ∀ R ∈ spec A, IsDeltaLocalEquation D X W m R G) {F : Set K}
    (hF : ∀ f ∈ F, f ∈ A ∧ ∀ R ∈ spec A, R ∉ preimageNonGoodLocus D X W → IsUnitIn R f) :
    RootCoverDerivationStable k K (fun a => l * D a) A m G F := by
  have hb := ChartProperties.subalgebraSpectrumProperties k
  intro L _ _ _ _ g hg hgen δ hδ A' hA'
  have hG0 : G ≠ 0 := (hG ⊤ (hb.top hA.2.1)).1
  have hg0 : g ≠ 0 := by
    intro h; rw [h, zero_pow hm.ne'] at hg; exact hG0 ((map_eq_zero (algebraMap K L)).1 hg.symm)
  have hadj : IntermediateField.adjoin K (insert g (Set.range (Fin.elim0 : Fin 0 → L))) = ⊤ := by
    rw [Set.range_eq_empty, insert_empty_eq]; exact hgen
  have hL := rootScaledDerivationPreservesKummerNormalisation k K D X W V hX.1 hX.2.2.1 hW hV A hA hAV l hl m G hm hG 0 Fin.elim0 (fun i => i.elim0)
    (fun _ _ _ _ i => i.elim0) L g Fin.elim0 hg (fun i => i.elim0) hadj δ hδ A' hA'
  have hint : ∀ a : A, algebraMap A L a ∈ A' := by
    intro a; rw [← SetLike.mem_coe, hA']; exact isIntegral_algebraMap
  let φ : A →+* A' := (algebraMap A L).codRestrict A' hint
  have hφ : ∀ a : A, ((φ a : A') : L) = algebraMap K L a := fun a => rfl
  have hintK : ∀ a ∈ A, algebraMap K L a ∈ A' := fun a ha => hint ⟨a, ha⟩

  have key : ∀ P : Ideal A', P.IsPrime →
      (∀ R ∈ spec A, (∀ a : A, (a : K) ∈ nonUnits R ↔ ∃ b : A', (b : L) = algebraMap K L a ∧ b ∈ P) → R ∉ preimageNonGoodLocus D X W) →
      (P.comap φ).IsPrime ∧ localizationAt A (P.comap φ) ∈ spec A ∧ localizationAt A (P.comap φ) ∉ preimageNonGoodLocus D X W ∧
        ∀ x ∈ localizationAt A (P.comap φ), algebraMap K L x ∈ localizationAt A' P := by
    intro P hP hZ
    have := hP
    let q : Ideal A := P.comap φ
    have hq : q.IsPrime := Ideal.comap_isPrime φ P
    have hR0 : localizationAt A q ∈ spec A := ⟨q, hq, rfl⟩
    have hcond : ∀ a : A, (a : K) ∈ nonUnits (localizationAt A q) ↔ ∃ b : A', (b : L) = algebraMap K L a ∧ b ∈ P := by
      intro a
      rw [mem_nonUnits_localizationAt_iff hq a]
      constructor
      · intro ha; exact ⟨φ a, rfl, ha⟩
      · rintro ⟨b, hb', hbP⟩
        have : b = φ a := Subtype.ext hb'
        show φ a ∈ P
        rw [← this]; exact hbP
    refine ⟨hq, hR0, hZ _ hR0 hcond, fun x hx => ?_⟩
    rw [← SetLike.mem_coe, ← localizationSet_eq_localizationAt hq] at hx
    obtain ⟨a, s, hs, hxs⟩ := hx
    have hsP : φ s ∉ P := hs
    rw [hxs, map_div₀, div_eq_mul_inv, ← hφ, ← hφ]
    exact Subalgebra.mul_mem _ (le_localizationAt A' P (φ a).2) (Algebra.subset_adjoin (Or.inr ⟨φ s, hsP, rfl⟩))

  have one_eq : ∀ R ∈ W, R ∉ preimageNonGoodLocus D X W → IsDeltaLocalEquation D X W m R 1 := by
    intro R hRW hRZ
    refine ⟨one_ne_zero, fun E hE hRE ν hν OX hOX hνOX => ⟨fun _ => AddValuation.map_one ν, fun hn => ?_⟩⟩
    exfalso
    obtain ⟨OX₀, hOX₀, hd₀⟩ := exists_centre_of_isPrincipalizingBlowupModel hW hRW
    have hlc₀ : InLogCanonicalLocus k D OX₀ := by by_contra h; exact hRZ ⟨hRW, OX₀, hOX₀, hd₀, h⟩
    have hWv : IsNormalVariety W := isVariety_of_isPrincipalizingBlowupModel hX.1 hW
    have hEl : IsLocalSubalgebra E := Seeing.isLocalSubalgebra_of_mem_isVariety hWv hE.1
    have hle := le_of_le_of_dominates_center hX.1 hOX₀ hOX hEl (le_trans hd₀.1 hRE) (dominates_of_valuationDominates hν hνOX)
    have h1 : (1 : K) ∈ nonGoodLocusIdeal D X OX₀ := by by_contra h; exact ((hX.2.2.1 OX₀ hOX₀).2 h) hlc₀
    have h2 : (1 : K) ∈ nonGoodLocusIdeal D X OX := by
      rw [(ChartProperties.idealSheafAxioms k).gen hX.1 hX.2.1 hOX₀ hOX hle]
      have : (1 : K) = (1 : OX) • (1 : K) := by simp
      rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span h1)
    exact (hX.2.2.1 OX hOX).1 hn h2

  have root : ∀ (y : L) (x : K) (a s : A), y ^ m = algebraMap K L x → (s : K) ≠ 0 → x = (a : K) / s →
      y * algebraMap K L s ∈ A' := by
    intro y x a s hy hs hx
    rw [← SetLike.mem_coe, hA']
    apply IsIntegral.of_pow hm
    have e : (y * algebraMap K L s) ^ m = algebraMap A L (a * s ^ (m - 1)) := by
      rw [mul_pow, hy, ← map_pow, ← map_mul, hx]
      show _ = algebraMap K L ((a : K) * (s : K) ^ (m - 1))
      congr 1
      obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
      rw [Nat.succ_sub_one, pow_succ]; field_simp
    rw [e]; exact isIntegral_algebraMap
  refine ⟨hL.1, ?_, ?_⟩
  · apply hL.2 g hg0
    intro P hP _ hZ
    obtain ⟨hq, hR0, hnZ, htr⟩ := key P hP hZ
    have hR0W : localizationAt A (P.comap φ) ∈ W := hV.1.1 (hAV hR0)
    obtain ⟨u1, u2⟩ := isDeltaLocalEquation_ratio_isUnit hX hW hm hR0W (hG _ hR0) (one_eq _ hR0W hnZ)
    rw [div_one] at u1; rw [one_div] at u2
    rw [← SetLike.mem_coe, ← localizationSet_eq_localizationAt hq] at u1 u2
    obtain ⟨a, s, hs, has⟩ := u1
    obtain ⟨a', s', hs', has'⟩ := u2
    have hs0 : (s : K) ≠ 0 := by
      intro h0; apply hs; rw [show s = 0 from Subtype.ext h0]; exact (P.comap φ).zero_mem
    have hs0' : (s' : K) ≠ 0 := by
      intro h0; apply hs'; rw [show s' = 0 from Subtype.ext h0]; exact (P.comap φ).zero_mem
    have hgs := root g G a s hg hs0 has
    have hgs' := root g⁻¹ G⁻¹ a' s' (by rw [inv_pow, hg, map_inv₀]) hs0' has'
    have hsP : φ s ∉ P := hs
    have hsP' : φ s' ∉ P := hs'
    have hsL : algebraMap K L s ≠ 0 := (map_ne_zero _).2 hs0
    have hsL' : algebraMap K L s' ≠ 0 := (map_ne_zero _).2 hs0'
    constructor
    · have e : g = g * algebraMap K L s * (algebraMap K L s)⁻¹ := by field_simp
      rw [e]
      exact Subalgebra.mul_mem _ (le_localizationAt A' P hgs) (Algebra.subset_adjoin (Or.inr ⟨φ s, hsP, rfl⟩))
    · have e : g⁻¹ = g⁻¹ * algebraMap K L s' * (algebraMap K L s')⁻¹ := by field_simp
      rw [e]
      exact Subalgebra.mul_mem _ (le_localizationAt A' P hgs') (Algebra.subset_adjoin (Or.inr ⟨φ s', hsP', rfl⟩))
  · intro f hf
    by_cases hf0 : f = 0
    · rw [hf0, map_zero, div_zero]; exact A'.zero_mem
    apply hL.2 (algebraMap K L f) ((map_ne_zero _).2 hf0)
    intro P hP _ hZ
    obtain ⟨hq, hR0, hnZ, htr⟩ := key P hP hZ
    obtain ⟨h1, -, h2⟩ := (hF f hf).2 _ hR0 hnZ
    exact ⟨htr f h1, by rw [← map_inv₀]; exact htr _ h2⟩

end Foliation.Curves.GlobalStep
