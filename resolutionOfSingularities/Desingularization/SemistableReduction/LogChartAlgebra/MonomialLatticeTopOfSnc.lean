import Desingularization.SemistableReduction.LogChartAlgebra.SncOfMonomialLatticeTop
open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution
namespace BoundaryComponents
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma exists_isUnit_div_laurentMonomial (hCG : LogCharts.LogChartPointHasLogCoord k) (hMonomialDivisorUnit : LogCharts.MonomialDivisorUnitTimesMonomial k) {π : Desingularization.LogRegularModels.IdealSheaf k K} {A' : Subalgebra k K} {r c d : ℕ}
    {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)} {y : Fin c → K} {W : Fin d → K} {a₀ : Fin r → ℤ}
    (hL : LogCharts.IsEtaleLogChart π A' e Q y W a₀) {ξ : Subalgebra k K} (hξA' : ξ ∈ Desingularization.LogRegularModels.spec A') {m : K}
    (hm : m ∈ Desingularization.LogRegularModels.monomials π ξ) : ∃ a ∈ Q, Desingularization.LogRegularModels.IsUnitIn ξ (m / LogCharts.laurentMonomial e a) := by
  obtain ⟨Cξ, φ, -, hCQ, -, hφU, -⟩ := hCG K π A' r c d e Q y W a₀ hL ξ hξA'
  obtain ⟨b', hb', hmb⟩ := hMonomialDivisorUnit K π ξ ⟨A', hL.1, hξA'⟩ Cξ m hm
  rw [hCQ] at hb'
  obtain ⟨b, hb, rfl⟩ := AddSubmonoid.mem_map.mp hb'
  exact ⟨b, hb, isU_div_of_isU_div_of_isU_div (laurentMonomial_ne_zero Cξ.e (φ b)) (laurentMonomial_ne_zero e b) hmb (hφU b)⟩

lemma addMonoidHom_apply_eq_sum_mul_single {r : ℕ} {ι : Type*} (L : (Fin r → ℤ) →+ (ι → ℤ)) (b : Fin r → ℤ) (ξ : ι) :
    L b ξ = ∑ j, b j * L (Pi.single j 1) ξ := by
  have hb : b = ∑ j, b j • (Pi.single j (1 : ℤ) : Fin r → ℤ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hb]
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, Pi.smul_apply, smul_eq_mul]
end

section
variable {k : Type u} [Field k]

theorem monomialLattice_eq_top_of_snc (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hGC : LogCharts.ExistsLogChartNearPoint k) (hCG : LogCharts.LogChartPointHasLogCoord k)
    (hMonomialDivisorUnit : LogCharts.MonomialDivisorUnitTimesMonomial k) (hMonoidMonomialsAreMonomial : LogCharts.MonoidMonomialsAreMonomial k) (hCF : LogCharts.LogChartFaceGeneralization k) (hFP : RadicalOfFaceComplementIsPrime k)
    {K : Type u} [Field K] [Algebra k K] {X : Desingularization.LogRegularModels.Model k K} {π₀ : Desingularization.LogRegularModels.IdealSheaf k K} {V : Desingularization.LogRegularModels.Model k K}
    (hGS : IsGoodModelOver X π₀ V) {R : Subalgebra k K} (hR : R ∈ V) (hsnc : Desingularization.LogRegularModels.IsRegularWithNormalCrossings (Desingularization.LogRegularModels.pullback X π₀) R) :
    monomialLattice V (Desingularization.LogRegularModels.pullback X π₀) R = ⊤ := by
  obtain ⟨hX, hπ₀, hVv, hOv, hgood⟩ := id hGS
  have hVo : Desingularization.LogRegularModels.IsOpenSubspace V V := ⟨subset_rfl, fun R hR => hV.pt hVv hR⟩
  have hπ : Desingularization.LogRegularModels.IsCoherentIdeal V (Desingularization.LogRegularModels.pullback X π₀) := (hI.pull_idl hX hVo hOv hπ₀).1
  obtain ⟨A, hA, hRA, hAV⟩ := hV.pt hVv hR
  obtain ⟨S, hSf, hSA, -, hS⟩ := hπ A hA hAV
  obtain ⟨C, hCQ⟩ := hsnc
  obtain ⟨s, hsA, hsU, a₀, hL⟩ := hGC K (Desingularization.LogRegularModels.pullback X π₀) A R hA hRA ⟨S, hSf, hSA, hS⟩ C
  obtain ⟨-, hspec⟩ := hB.away_chart hA hsA hsU.2.1
  have hRA' : R ∈ Desingularization.LogRegularModels.spec (away A s) := by rw [hspec]; exact ⟨hRA, hsU⟩
  have hA'V : Desingularization.LogRegularModels.spec (away A s) ⊆ V := by rw [hspec]; exact fun R' hR' => hAV hR'.1
  have hA'R : away A s ≤ R := (hB.spec_iff.mp hRA').2.1
  have hPtR : IsPoint R := ⟨A, hA, hRA⟩
  have hπR : Desingularization.LogRegularModels.pullback X π₀ R ⊆ R := (hI.at_pt hVo hπ hR).1
  have hQM : ∀ b ∈ C.Q, LogCharts.laurentMonomial C.e b ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) R := fun b hb =>
    (hMonoidMonomialsAreMonomial K (Desingularization.LogRegularModels.pullback X π₀) R hPtR hπR C b hb).1
  have hQR : ∀ b ∈ C.Q, LogCharts.laurentMonomial C.e b ∈ R := fun b hb => (hQM b hb).1
  have hfin : (components V (Desingularization.LogRegularModels.pullback X π₀) R).Finite :=
    (strata_finite_of_isGoodModelOver k hB hV hI hGC hCG hMonomialDivisorUnit K X π₀ V hGS).subset (fun ξ hξ => ⟨hξ.1, hξ.2.2.1⟩)
  have hcomp : ∀ ξ ∈ components V (Desingularization.LogRegularModels.pullback X π₀) R, ∃ g ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) ξ, ¬ Desingularization.LogRegularModels.IsUnitIn ξ g ∧
      (∀ m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) ξ, ∃ n : ℕ, Desingularization.LogRegularModels.IsUnitIn ξ (m / g ^ n)) ∧
      ∀ a, Desingularization.LogRegularModels.IsUnitIn ξ (LogCharts.laurentMonomial C.e a / g ^ (ord (Desingularization.LogRegularModels.pullback X π₀) ξ (LogCharts.laurentMonomial C.e a))) := by
    intro ξ hξ
    exact exists_generator_isU_div_pow_ord hξ.2.2 C.gen (fun b hb => mem_mono_pull_of_le hB hV hI hX hπ₀ hVv hOv hR hξ.1 hξ.2.1 (hQM b hb))
  have hadd : ∀ ξ ∈ components V (Desingularization.LogRegularModels.pullback X π₀) R, ∀ a b, ord (Desingularization.LogRegularModels.pullback X π₀) ξ (LogCharts.laurentMonomial C.e (a + b)) =
      ord (Desingularization.LogRegularModels.pullback X π₀) ξ (LogCharts.laurentMonomial C.e a) + ord (Desingularization.LogRegularModels.pullback X π₀) ξ (LogCharts.laurentMonomial C.e b) := by
    intro ξ hξ a b
    obtain ⟨g, hg, hgU, hall, hexp⟩ := hcomp ξ hξ
    apply ord_eq_of_isU_div_zpow hg hgU hall
    have e1 : LogCharts.laurentMonomial C.e (a + b) / g ^ (ord (Desingularization.LogRegularModels.pullback X π₀) ξ (LogCharts.laurentMonomial C.e a) + ord (Desingularization.LogRegularModels.pullback X π₀) ξ (LogCharts.laurentMonomial C.e b)) =
        (LogCharts.laurentMonomial C.e a / g ^ (ord (Desingularization.LogRegularModels.pullback X π₀) ξ (LogCharts.laurentMonomial C.e a))) *
        (LogCharts.laurentMonomial C.e b / g ^ (ord (Desingularization.LogRegularModels.pullback X π₀) ξ (LogCharts.laurentMonomial C.e b))) := by
      rw [laurentMonomial_add, zpow_add₀ hg.2.1]; field_simp
    rw [e1]; exact isUnit_mul (hexp a) (hexp b)
  let lam : (Fin C.r → ℤ) →+ (components V (Desingularization.LogRegularModels.pullback X π₀) R → ℤ) :=
    { toFun := fun a ξ => ord (Desingularization.LogRegularModels.pullback X π₀) ξ.1 (LogCharts.laurentMonomial C.e a)
      map_zero' := by
        funext ξ; rw [laurentMonomial_zero]; exact ord_eq_zero_of_isU (isUnit_one _)
      map_add' := by intro a b; funext ξ; exact hadd ξ.1 ξ.2 a b }
  have hlam : ∀ a (ξ : components V (Desingularization.LogRegularModels.pullback X π₀) R), lam a ξ = ord (Desingularization.LogRegularModels.pullback X π₀) ξ.1 (LogCharts.laurentMonomial C.e a) := fun _ _ => rfl
  have hU0 : ∀ (ξ : components V (Desingularization.LogRegularModels.pullback X π₀) R) a, Desingularization.LogRegularModels.IsUnitIn ξ.1 (LogCharts.laurentMonomial C.e a) ↔ lam a ξ = 0 := by
    intro ξ a
    obtain ⟨g, hg, hgU, hall, hexp⟩ := hcomp ξ.1 ξ.2
    constructor
    · intro h; exact ord_eq_zero_of_isU h
    · intro h; have := hexp a; rw [← hlam, h, zpow_zero, div_one] at this; exact this
  let δ : Fin C.r → (Fin C.r → ℤ) := fun i => Pi.single i 1
  have hδQ : ∀ i, δ i ∈ C.Q := fun i => (hCQ _).mpr fun j => by
    simp only [δ, Pi.single_apply]; split_ifs <;> omega
  have hnn : ∀ (ξ : components V (Desingularization.LogRegularModels.pullback X π₀) R) a, a ∈ C.Q → 0 ≤ lam a ξ := by
    intro ξ a ha
    obtain ⟨g, hg, hgU, -, hexp⟩ := hcomp ξ.1 ξ.2
    exact (mem_iff_nonneg_of_isU_div_zpow hg.1 hg.2.1 hgU (hexp a)).mp (ξ.2.2.1 (hQR a ha))
  have hge : ∀ (ξ : components V (Desingularization.LogRegularModels.pullback X π₀) R) b i, b ∈ C.Q → b i * lam (δ i) ξ ≤ lam b ξ := by
    intro ξ b i hb
    rw [addMonoidHom_apply_eq_sum_mul_single lam b ξ]
    exact Finset.single_le_sum (f := fun j => b j * lam (δ j) ξ)
      (fun j _ => mul_nonneg ((hCQ b).mp hb j) (hnn ξ _ (hδQ j))) (Finset.mem_univ i)
  classical
  have hR0 : ∀ b ∈ C.Q, Desingularization.LogRegularModels.IsUnitIn R (LogCharts.laurentMonomial C.e b) → b = 0 := by
    intro b hb hbU
    by_contra hb0
    have h1 : LogCharts.laurentMonomial C.e b ∈ Desingularization.LogRegularModels.nonUnits R := by
      rw [C.maxl]; exact Submodule.subset_span (Or.inl ⟨b, hb, hb0, rfl⟩)
    exact h1.2 hbU
  have hFi : ∀ i, ∃ ηi ∈ Desingularization.LogRegularModels.spec R, (∀ R' ∈ Desingularization.LogRegularModels.spec R, ((∀ b ∈ C.Q, b i ≠ 0 → ¬ Desingularization.LogRegularModels.IsUnitIn R' (LogCharts.laurentMonomial C.e b)) ↔ R' ≤ ηi)) ∧
      ∀ b ∈ C.Q, b i = 0 → Desingularization.LogRegularModels.IsUnitIn ηi (LogCharts.laurentMonomial C.e b) := by
    intro i
    let Fi : AddSubmonoid (Fin C.r → ℤ) :=
      { carrier := {b | b ∈ C.Q ∧ b i = 0}
        add_mem' := by
          rintro b1 b2 ⟨h1, u1⟩ ⟨h2, u2⟩
          exact ⟨C.Q.add_mem h1 h2, by simp [u1, u2]⟩
        zero_mem' := ⟨C.Q.zero_mem, rfl⟩ }
    have hFiQ : Fi ≤ C.Q := fun b hb => hb.1
    have hFiface : ∀ b ∈ C.Q, ∀ b' ∈ C.Q, b + b' ∈ Fi → b ∈ Fi := by
      rintro b hb b' hb' ⟨-, h⟩
      have h1 := (hCQ b).mp hb i
      have h2 := (hCQ b').mp hb' i
      simp only [Pi.add_apply] at h
      exact ⟨hb, by omega⟩
    have hFiR : ∀ b ∈ C.Q, Desingularization.LogRegularModels.IsUnitIn R (LogCharts.laurentMonomial C.e b) → b ∈ Fi := by
      intro b hb hU; rw [hR0 b hb hU]; exact Fi.zero_mem
    obtain ⟨R'', hR''A', hRR'', hR''F⟩ :=
      hCF K (Desingularization.LogRegularModels.pullback X π₀) (away A s) C.r C.c C.d C.e C.Q Fi C.y C.W a₀ hL hFiQ hFiface R hRA' hFiR
    obtain ⟨ηi, hηiR, hchar⟩ := hFP K (Desingularization.LogRegularModels.pullback X π₀) R hPtR C Fi hFiQ hFiface
    have hR''R : R'' ∈ Desingularization.LogRegularModels.spec R := hB.mid hR''A' hA'R hRR''
    have hR''η : R'' ≤ ηi := (hchar R'' hR''R).mp (fun b hb hbF hU => hbF ((hR''F b hb).mp hU))
    refine ⟨ηi, hηiR, fun R' hR' => ?_, fun b hb hbi => isU_of_le hR''η ((hR''F b hb).mpr ⟨hb, hbi⟩)⟩
    rw [← hchar R' hR']
    constructor
    · intro h b hb hbF; exact h b hb (fun h0 => hbF ⟨hb, h0⟩)
    · intro h b hb hbi; exact h b hb (fun hF => hbi hF.2)
  have huniq : ∀ ξ : components V (Desingularization.LogRegularModels.pullback X π₀) R, ∀ i j, 1 ≤ lam (δ i) ξ → 1 ≤ lam (δ j) ξ → i = j := by
    intro ξ i j hi hj
    by_contra hij
    obtain ⟨ηi, hηiR, hchar, hunit⟩ := hFi i
    have hξR : ξ.1 ∈ Desingularization.LogRegularModels.spec R := (hV.gen hVv hR).mpr ⟨ξ.2.1, ξ.2.2.1⟩
    have hξη : ξ.1 ≤ ηi := (hchar ξ.1 hξR).mp (fun b hb hbi hU => by
      have h1 := hge ξ b i hb
      have h2 : 0 ≤ b i := (hCQ b).mp hb i
      have h3 := (hU0 ξ b).mp hU
      have h4 : 1 ≤ b i := by omega
      nlinarith)
    have hp := hnn ξ _ (hδQ j)
    have hq := hnn ξ _ (hδQ i)
    let d := (lam (δ j) ξ).toNat • δ i - (lam (δ i) ξ).toNat • δ j
    have hd0 : lam d ξ = 0 := by
      have e1 : lam d ξ = ((lam (δ j) ξ).toNat : ℤ) * lam (δ i) ξ - ((lam (δ i) ξ).toNat : ℤ) * lam (δ j) ξ := by
        simp only [d, map_sub, map_nsmul, Pi.sub_apply, Pi.smul_apply]
        simp only [nsmul_eq_mul]
      rw [e1, Int.toNat_of_nonneg hp, Int.toNat_of_nonneg hq]; ring
    have hdU : Desingularization.LogRegularModels.IsUnitIn ηi (LogCharts.laurentMonomial C.e d) := isU_of_le hξη ((hU0 ξ d).mpr hd0)
    have hqU : Desingularization.LogRegularModels.IsUnitIn ηi (LogCharts.laurentMonomial C.e ((lam (δ i) ξ).toNat • δ j)) :=
      hunit _ (C.Q.nsmul_mem (hδQ j) _) (by simp [δ, Pi.single_apply, Ne.symm hij])
    have hpU : Desingularization.LogRegularModels.IsUnitIn ηi (LogCharts.laurentMonomial C.e ((lam (δ j) ξ).toNat • δ i)) := by
      have e1 : (lam (δ j) ξ).toNat • δ i = d + (lam (δ i) ξ).toNat • δ j := by simp [d]
      rw [e1, laurentMonomial_add]; exact isUnit_mul hdU hqU
    refine ((hchar ηi hηiR).mpr le_rfl) _ (C.Q.nsmul_mem (hδQ i) _) ?_ hpU
    have hδii : δ i i = 1 := by simp [δ]
    rw [Pi.smul_apply, hδii, nsmul_eq_mul, mul_one]
    omega
  have hzero : ∀ (ξ : components V (Desingularization.LogRegularModels.pullback X π₀) R) i j, 1 ≤ lam (δ i) ξ → j ≠ i → lam (δ j) ξ = 0 := by
    intro ξ i j hi hji
    have := hnn ξ _ (hδQ j)
    by_contra h
    exact hji (huniq ξ j i (by omega) hi)
  have hex : ∀ ξ : components V (Desingularization.LogRegularModels.pullback X π₀) R, ∃ i, lam (δ i) ξ = 1 := by
    intro ξ
    obtain ⟨g, hg, hgU, hall, -⟩ := hcomp ξ.1 ξ.2
    have hξA' : ξ.1 ∈ Desingularization.LogRegularModels.spec (away A s) := hV.chart_mem hVv hA'V ξ.2.1 (le_trans hA'R ξ.2.2.1)
    obtain ⟨a, haQ, hga⟩ := exists_isUnit_div_laurentMonomial hCG hMonomialDivisorUnit hL hξA' hg
    have h1 : lam a ξ = 1 := by
      rw [hlam]; apply ord_eq_of_isU_div_zpow hg hgU hall
      rw [zpow_one, ← inv_div]; exact isUnit_inv hga
    have hterm : ∀ j, 0 ≤ a j * lam (δ j) ξ := fun j => mul_nonneg ((hCQ a).mp haQ j) (hnn ξ _ (hδQ j))
    rw [addMonoidHom_apply_eq_sum_mul_single lam a ξ] at h1
    obtain ⟨j, hj⟩ : ∃ j, 1 ≤ a j * lam (δ j) ξ := by
      by_contra hno
      push Not at hno
      have : ∑ j, a j * lam (δ (j)) ξ = 0 :=
        Finset.sum_eq_zero fun j _ => le_antisymm (by have := hno j; omega) (hterm j)
      change ∑ j, a j * lam (Pi.single j 1) ξ = 1 at h1
      change ∑ j, a j * lam (Pi.single j 1) ξ = 0 at this
      omega
    have haj : 0 ≤ a j := (hCQ a).mp haQ j
    have hLj : 1 ≤ lam (δ j) ξ := by
      by_contra h; push Not at h
      have := hnn ξ _ (hδQ j)
      nlinarith
    have hsum1 : ∑ k, a k * lam (δ k) ξ = a j * lam (δ j) ξ :=
      Finset.sum_eq_single j (fun k _ hk => by rw [hzero ξ j k hLj hk, mul_zero])
        (fun h => absurd (Finset.mem_univ j) h)
    change ∑ k, a k * lam (Pi.single k 1) ξ = 1 at h1
    change ∑ k, a k * lam (Pi.single k 1) ξ = a j * lam (Pi.single j 1) ξ at hsum1
    rw [hsum1] at h1
    refine ⟨j, ?_⟩
    change lam (Pi.single j 1) ξ = 1
    change 1 ≤ lam (Pi.single j 1) ξ at hLj
    have ha1 : 1 ≤ a j := by
      by_contra h; push Not at h
      have : a j = 0 := by omega
      rw [this, zero_mul] at h1; exact absurd h1 (by norm_num)
    nlinarith
  have hnuξ : ∀ (ξ : components V (Desingularization.LogRegularModels.pullback X π₀) R) i, 1 ≤ lam (δ i) ξ → ∀ b ∈ C.Q, (Desingularization.LogRegularModels.IsUnitIn ξ.1 (LogCharts.laurentMonomial C.e b) ↔ b i = 0) := by
    intro ξ i hi b hb
    rw [hU0 ξ b, addMonoidHom_apply_eq_sum_mul_single lam b ξ]
    have hsum1 : ∑ k, b k * lam (δ k) ξ = b i * lam (δ i) ξ :=
      Finset.sum_eq_single i (fun k _ hk => by rw [hzero ξ i k hi hk, mul_zero])
        (fun h => absurd (Finset.mem_univ i) h)
    change ∑ k, b k * lam (Pi.single k 1) ξ = _ ↔ _
    change ∑ k, b k * lam (Pi.single k 1) ξ = b i * lam (Pi.single i 1) ξ at hsum1
    change 1 ≤ lam (Pi.single i 1) ξ at hi
    rw [hsum1]
    constructor
    · intro h; rcases mul_eq_zero.mp h with h | h
      · exact h
      · omega
    · intro h; rw [h, zero_mul]
  have hsame : ∀ ξ ξ' : components V (Desingularization.LogRegularModels.pullback X π₀) R, ∀ i, 1 ≤ lam (δ i) ξ → 1 ≤ lam (δ i) ξ' → ξ'.1 ≤ ξ.1 := by
    intro ξ ξ' i hi hi'
    obtain ⟨ηi, hηiR, hchar, -⟩ := hFi i
    have hR' : ∀ ζ : components V (Desingularization.LogRegularModels.pullback X π₀) R, 1 ≤ lam (δ i) ζ → ζ.1 ≤ ηi := by
      intro ζ hζ
      have hζR : ζ.1 ∈ Desingularization.LogRegularModels.spec R := (hV.gen hVv hR).mpr ⟨ζ.2.1, ζ.2.2.1⟩
      exact (hchar ζ.1 hζR).mp (fun b hb hbi hU => hbi ((hnuξ ζ i hζ b hb).mp hU))
    have hηξ : ηi ≤ ξ.1 := le_of_not_isU_laurentMonomial hB hV hCG hMonomialDivisorUnit hVv hL hA'V ξ.2.1 (le_trans hA'R ξ.2.2.1) ξ.2.2.2.1
      (hB.mid hηiR ξ.2.2.1 (hR' ξ hi)) (fun b hb hnu => (hchar ηi hηiR).mpr le_rfl b hb
        (fun h0 => hnu ((hnuξ ξ i hi b hb).mpr h0)))
    exact le_trans (hR' ξ' hi') hηξ
  have hsingle : ∀ ξ : components V (Desingularization.LogRegularModels.pullback X π₀) R, Pi.single ξ 1 ∈ monomialLattice V (Desingularization.LogRegularModels.pullback X π₀) R := by
    intro ξ
    obtain ⟨i, hi⟩ := hex ξ
    have hL1 : lam (δ i) = Pi.single ξ 1 := by
      funext ξ'
      by_cases h : ξ' = ξ
      · subst h; rw [Pi.single_eq_same]; exact hi
      · rw [Pi.single_eq_of_ne h]
        by_contra hne
        have h1 : 1 ≤ lam (δ i) ξ' := by have := hnn ξ' _ (hδQ i); omega
        have h2 : 1 ≤ lam (δ i) ξ := by rw [hi]
        exact h (Subtype.ext (le_antisymm (hsame ξ ξ' i h2 h1) (hsame ξ' ξ i h1 h2)))
    rw [← hL1]
    exact AddSubgroup.subset_closure ⟨LogCharts.laurentMonomial C.e (δ i), hQM _ (hδQ i), rfl⟩
  rw [eq_top_iff]
  intro f _
  have := hfin.fintype
  have hf : f = ∑ ξ, f ξ • (Pi.single ξ 1 : components V (Desingularization.LogRegularModels.pullback X π₀) R → ℤ) := by
    ext ξ; simp [Finset.sum_apply, Pi.single_apply]
  rw [hf]
  exact AddSubgroup.sum_mem _ fun ξ _ => AddSubgroup.zsmul_mem _ (hsingle ξ) _
end
end BoundaryComponents
end Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution
