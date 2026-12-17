import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionChartExistence
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeVariety Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties
universe u

namespace ToricExtensionTube
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K']

theorem toFun_prod {L : Type u} [Field L] [Algebra k L] (w : LocalSeminorm k L) {n : ℕ} {s : Fin n → L} (hs : ∀ i, s i ∈ w.R) :
    w.v (∏ i, s i) = ∏ i, w.v (s i) := by
  have key : ∀ t : Finset (Fin n), w.v (∏ i ∈ t, s i) = ∏ i ∈ t, w.v (s i) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp [w.one]
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        w.mul _ (hs a) _ (Subalgebra.prod_mem _ fun i _ => hs i), ih]
  exact key Finset.univ

variable (hB : ChartAxioms k) (hV : VarietyProperties k) (hP : ValuativePointProperties k) (hX : ToricExtensionIsVariety k) [FaithfulSMul k K] {j : ℕ} (F : EquivariantBoundaryVariety k K j)
  {c₀ : ℕ} (hc : 0 < c₀) {μ : K'} (htr : Transcendental K μ) (hadj : IntermediateField.adjoin K {μ} = ⊤)
  (F' : EquivariantBoundaryVariety k K' (j + 1)) (hF'X : F'.X = cube F.X F.π c₀ μ) (hF'π : ∀ R' ∈ F'.X, F'.π R' = pullToExtension F.X F.π R')
include hB hV hP hX hc htr hadj hF'X hF'π

theorem mem_tube_and_idealNorm_le_of_mem_tube {w' : LocalSeminorm k K'} (hw : w' ∈ F'.tube F'.X) {w : LocalSeminorm k K} (hres : w'.RestrictsTo w) :
    w ∈ F.tube F.X ∧ idealNorm F.X (idealPow F.π c₀) w ≤ w'.v μ ∧ w'.v μ ≤ 1 := by
  have : FaithfulSMul k K' := faithfulSMul_extensionField (K := K)
  obtain ⟨hRX, h1, R'₁, hR'₁, hc'⟩ := hw
  have h1' : (1 : K') ∈ pullToExtension F.X F.π w'.R := hF'π _ hRX ▸ h1
  rw [hF'X] at hRX hR'₁
  obtain ⟨hdX, hd1, _⟩ := comapBase_mem_of_one_mem_pullToExtension hB hV hX F hc htr hadj hRX h1'
  obtain ⟨_, R₁, hR₁, hd₁, _⟩ := toricExtensionDominatesUnique k hB hV K j F c₀ hc K' μ htr hadj R'₁ hR'₁
  have hcw := isCentredAt_of_dominates hd₁ hres hc'
  have hμR := generator_mem_of_mem_cube hR'₁
  refine ⟨⟨by rw [hres.1]; exact hdX, by rw [hres.1]; exact hd1, R₁, hR₁, hcw⟩, ?_, (hc'.2 μ hμR).1⟩
  refine Real.sSup_le ?_ (w'.nonneg μ)
  rintro t ⟨R₂, hR₂, hc₂, f, hf, rfl⟩
  rw [hP.cen_uniq F.var hR₂ hR₁ hc₂ hcw] at hf
  have hm : algebraMap K K' f ∈ pullToExtension F.X (idealPow F.π c₀) R'₁ :=
    Submodule.subset_span ⟨f, ⟨R₁, hR₁, hd₁, hf⟩, rfl⟩
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1
    (show algebraMap K K' f ∈ Submodule.span R'₁ {μ} from hR'₁.2 hm)
  rw [Subalgebra.smul_def, smul_eq_mul] at ha
  rw [hres.2 f, ← ha, w'.mul _ (hc'.1 a.2) _ (hc'.1 hμR)]
  have := (hc'.2 _ a.2).1
  nlinarith [w'.nonneg (a : K'), w'.nonneg μ]

theorem mem_tube_of_idealNorm_le_toFun {w' : LocalSeminorm k K'} (hRX : w'.R ∈ F'.X) {w : LocalSeminorm k K} (hres : w'.RestrictsTo w) (hwt : w ∈ F.tube F.X)
    (hn : idealNorm F.X (idealPow F.π c₀) w ≤ w'.v μ) (hμ1 : w'.v μ ≤ 1) : w' ∈ F'.tube F'.X := by
  have : FaithfulSMul k K' := faithfulSMul_extensionField (K := K)
  obtain ⟨hwX, hw1, R, hR, hcw⟩ := hwt
  have hRc : w'.R ∈ cube F.X F.π c₀ μ := hF'X ▸ hRX
  have hdw : Dominates (comapBase w'.R) w.R := by rw [hres.1]; exact ⟨le_rfl, subset_rfl⟩
  have h1' : (1 : K') ∈ pullToExtension F.X F.π w'.R :=
    Submodule.subset_span ⟨1, ⟨w.R, hwX, hdw, hw1⟩, map_one _⟩
  obtain ⟨_, _, hu⟩ := comapBase_mem_of_one_mem_pullToExtension hB hV hX F hc htr hadj hRc h1'
  obtain ⟨A, S, _, hRA, _, hSA, hSg, _, hCeq⟩ := exists_toricExtensionChart hB hV hX F hc htr hadj hR
  obtain ⟨A₁, hA₁, hRA₁, hA₁X⟩ := hV.pt F.var hR
  obtain ⟨T, hTf, hTA, ⟨t₀, ht₀, _⟩, hTg⟩ := F.idl A₁ hA₁ hA₁X
  have hnorm := (hP.norm F.var hR hcw hTf ⟨t₀, ht₀⟩
    (fun t ht => le_of_mem_spec hRA₁ (hTA ht)) (hTg R hRA₁)).2
  have hpow := (hP.norm_ops F.var F.idl F.idl ⟨R, hR, hcw⟩).2.2.1 c₀
  have hle : ∀ s : Fin c₀ → K, (∀ i, s i ∈ S) → w.v (∏ i, s i) ≤ w'.v μ := by
    intro s hs
    have hsR : ∀ i, s i ∈ w.R := fun i => hcw.1 (le_of_mem_spec hRA (hSA (hs i)))
    have hsπ : ∀ i, s i ∈ F.π R := fun i => by
      rw [hSg R hRA]; exact Submodule.subset_span (hs i)
    rw [toFun_prod w hsR]
    calc ∏ i, w.v (s i) ≤ ∏ _i : Fin c₀, idealNorm F.X F.π w :=
          Finset.prod_le_prod₀ (fun i _ => w.nonneg _) (fun i _ => hnorm _ (hsπ i))
      _ = idealNorm F.X (idealPow F.π c₀) w := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hpow]
      _ ≤ w'.v μ := hn
  have hAw : ∀ a ∈ A, algebraMap K K' a ∈ integers w' := by
    intro a ha
    have haw : a ∈ w.R := hcw.1 (le_of_mem_spec hRA ha)
    have hv := (hcw.2 a (le_of_mem_spec hRA ha)).1
    rw [hres.1] at haw
    rw [hres.2 a] at hv
    exact ⟨haw, hv⟩
  have hgen : Algebra.adjoin k ((adjoinElement A μ : Set K') ∪
      {x | ∃ s : Fin c₀ → K, (∀ i, s i ∈ S) ∧ x = algebraMap K K' (∏ i, s i) / μ}) ≤ integers w' := by
    refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨s, hs, rfl⟩)
    · refine (Algebra.adjoin_le ?_ : adjoinElement A μ ≤ integers w') hx
      rintro y (⟨a, ha, rfl⟩ | hy)
      · exact hAw a ha
      · rw [Set.mem_singleton_iff.1 hy]; exact ⟨hu.1, hμ1⟩
    · have hPw : algebraMap K K' (∏ i, s i) ∈ w'.R :=
        (hAw (∏ i, s i) (Subalgebra.prod_mem _ fun i _ => hSA (hs i))).1
      rw [div_eq_mul_inv]
      refine ⟨w'.R.mul_mem hPw hu.2.2, ?_⟩
      rw [w'.mul _ hPw _ hu.2.2, ← hres.2]
      have hi := toFun_mul_toFun_inv hu
      have := hle s hs
      nlinarith [w'.nonneg μ⁻¹, w.nonneg (∏ i, s i)]
  have hCow := normalization_le_integers hB w' (mem_of_isIntegral_of_mem_cube hB hV hX F hc htr hadj hRc) hgen
  obtain ⟨R', hR'C, hcen⟩ := hP.cen_ex (fun x hx => (hCow hx).1) (fun x hx => (hCow hx).2)
  have hR'C' : R' ∈ spec (toricExtensionChart A S c₀ μ) := hR'C
  rw [hCeq] at hR'C'
  exact ⟨hRX, by rw [hF'π _ hRX]; exact h1', R', hF'X ▸ hR'C'.1, hcen⟩

theorem idealNorm_eq_of_restrictsTo {w' : LocalSeminorm k K'} (hw : w' ∈ F'.tube F'.X) {w : LocalSeminorm k K} (hres : w'.RestrictsTo w) :
    idealNorm F'.X F'.π w' = idealNorm F.X F.π w := by
  have : FaithfulSMul k K' := faithfulSMul_extensionField (K := K)
  obtain ⟨_, _, R'₁, hR'₁F, hc'⟩ := hw
  have hR'₁ : R'₁ ∈ cube F.X F.π c₀ μ := hF'X ▸ hR'₁F
  obtain ⟨_, R₁, hR₁, hd₁, huniq⟩ := toricExtensionDominatesUnique k hB hV K j F c₀ hc K' μ htr hadj R'₁ hR'₁
  have hcw := isCentredAt_of_dominates hd₁ hres hc'
  obtain ⟨A₁, hA₁, hRA₁, hA₁X⟩ := hV.pt F.var hR₁
  obtain ⟨T, hTf, hTA, ⟨t₀, ht₀, _⟩, hTg⟩ := F.idl A₁ hA₁ hA₁X
  have hTR : T ⊆ R₁ := fun t ht => le_of_mem_spec hRA₁ (hTA ht)
  have hTπ : T ⊆ F.π R₁ := by rw [hTg R₁ hRA₁]; exact Submodule.subset_span
  obtain ⟨⟨g, hg, hgn⟩, hb⟩ := hP.norm F.var hR₁ hcw hTf ⟨t₀, ht₀⟩ hTR (hTg R₁ hRA₁)
  have hπ' : F'.π R'₁ = spanIn R'₁ (algebraMap K K' '' T) := by
    rw [hF'π _ hR'₁F]
    apply Set.Subset.antisymm
    · intro x hx
      have hx' : x ∈ Submodule.span R'₁
          (algebraMap K K' '' {f | ∃ R ∈ F.X, Dominates (comapBase R'₁) R ∧ f ∈ F.π R}) := hx
      refine (Submodule.span_le.2 ?_ :
        Submodule.span R'₁ _ ≤ Submodule.span R'₁ (algebraMap K K' '' T)) hx'
      rintro _ ⟨f, ⟨R, hR, hd, hf⟩, rfl⟩
      rw [huniq R hR hd, hTg R₁ hRA₁] at hf
      exact algebraMap_mem_spanIn_image (K := K) (K' := K') (fun a ha => hd₁.1 ha) hf
    · refine Submodule.span_mono ?_
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨t, ⟨R₁, hR₁, hd₁, hTπ ht⟩, rfl⟩
  obtain ⟨⟨g', hg', hg'n⟩, hb'⟩ := hP.norm F'.var hR'₁F hc' (hTf.image _) ⟨_, t₀, ht₀, rfl⟩
    (by rintro _ ⟨t, ht, rfl⟩; exact hd₁.1 (hTR ht)) hπ'
  obtain ⟨g₀, hg₀, rfl⟩ := hg'
  apply le_antisymm
  · rw [hg'n, ← hres.2]; exact hb _ (hTπ hg₀)
  · rw [hgn, hres.2]; apply hb'; rw [hπ']; exact Submodule.subset_span ⟨g, hg, rfl⟩
end ToricExtensionTube

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionTube in
theorem toricExtensionTubeEq_of_toricExtensionIsVariety (k : Type u) [CommRing k] (hB : ChartAxioms k) (hV : VarietyProperties k) (hP : ValuativePointProperties k) (hX : ToricExtensionIsVariety k) :
    ToricExtensionTubeEq k := by
  intro K _ _ _ j F c₀ hc K' _ _ _ _ μ htr hadj F' hF'X hF'π
  refine ⟨fun w' => ⟨fun hw => ?_, fun ⟨hRX, w, hres, hwt, hn, hμ⟩ =>
    mem_tube_of_idealNorm_le_toFun hB hV hP hX F hc htr hadj F' hF'X hF'π hRX hres hwt hn hμ⟩,
    fun w' w hres => ⟨fun hL => ?_, fun ⟨hL, hwt'⟩ => ?_⟩⟩
  · obtain ⟨h1, h2, h3⟩ := mem_tube_and_idealNorm_le_of_mem_tube hB hV hP hX F hc htr hadj F' hF'X hF'π hw (restrictsTo_restrict w')
    exact ⟨hw.1, restrict w', restrictsTo_restrict w', h1, h2, h3⟩
  · refine ⟨⟨(mem_tube_and_idealNorm_le_of_mem_tube hB hV hP hX F hc htr hadj F' hF'X hF'π hL.1 hres).1, ?_⟩, hL.1⟩
    rw [← idealNorm_eq_of_restrictsTo hB hV hP hX F hc htr hadj F' hF'X hF'π hL.1 hres]; exact hL.2
  · refine ⟨hwt', ?_⟩
    rw [idealNorm_eq_of_restrictsTo hB hV hP hX F hc htr hadj F' hF'X hF'π hwt' hres]; exact hL.2

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
