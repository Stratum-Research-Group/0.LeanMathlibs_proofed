import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.NullCubeLocalization
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ToricResolution.LogChartProperties
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.GoodLocusUnderToricMap
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.AffineChartsOfUnitAdjunction
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.InvariantChartDescent
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.InitialFrame
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.ChartLocalizationAway
namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.GoodDescentAlongCube
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GoodUnderToricMapOnWall
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem mul_zpow_neg_mem_of_mem_normalizedAdjoinUnit {i : K →ₐ[k] K'} {μ : K'} (hμ : μ ≠ 0) {c : K} (hc : c ≠ 0) {C : Subalgebra k K}
    (hD : (NormalizedAdjoinUnit.normalizedAdjoinUnit i C (μ ^ 1 * i c)).comap i = C) {a : K} {n : ℤ}
    (h : i a * μ ^ n ∈ NormalizedAdjoinUnit.normalizedAdjoinUnit i C (μ ^ 1 * i c)) : a * c ^ (-n) ∈ C := by
  have hu0 : μ ^ 1 * i c ≠ 0 := mul_ne_zero (pow_ne_zero _ hμ) ((map_ne_zero i).2 hc)
  have hu : IsUnitIn (NormalizedAdjoinUnit.normalizedAdjoinUnit i C (μ ^ 1 * i c)) (μ ^ 1 * i c) :=
    ⟨GoodUnderToricMapOnWall.le_normalization _ (Algebra.subset_adjoin (Or.inr (Or.inl rfl))), hu0,
      GoodUnderToricMapOnWall.le_normalization _ (Algebra.subset_adjoin (Or.inr (Or.inr rfl)))⟩
  have h2 := Subalgebra.mul_mem _ h (WeightGenerators.zpow_mem_of_isUnitIn hu (-n))
  have e := WeightGenerators.pow_mul_zpow_neg_eq_apply i hμ a c n 1
  rw [pow_one (i a * μ ^ n), pow_one a] at e
  rw [e] at h2
  rw [← hD]
  exact h2

theorem cubeChartOfGenerator_le_normalizedAdjoinUnit (hB : SubalgebraSpecProperties k) {i : K →ₐ[k] K'} {μ : K'} (hμ : μ ≠ 0) {A₀ C : Subalgebra k K} (hAC : A₀ ≤ C)
    {t c : K} {N : ℕ} (hc : c ≠ 0) (hcinv : c⁻¹ ∈ C) (hct : t ^ N * c ∈ C) :
    cubeChartOfGenerator i A₀ t (fun _ : Unit => μ) (fun _ => N) ≤ NormalizedAdjoinUnit.normalizedAdjoinUnit i C (μ ^ 1 * i c) := by
  apply Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizedBlowupProperties.normalization_mono hB
  have hic : i c ≠ 0 := (map_ne_zero i).2 hc
  have hu : μ ^ 1 * i c ∈ Algebra.adjoin k (i '' (C : Set K) ∪ {μ ^ 1 * i c, (μ ^ 1 * i c)⁻¹}) :=
    Algebra.subset_adjoin (Or.inr (Or.inl rfl))
  have hu' : (μ ^ 1 * i c)⁻¹ ∈ Algebra.adjoin k (i '' (C : Set K) ∪ {μ ^ 1 * i c, (μ ^ 1 * i c)⁻¹}) :=
    Algebra.subset_adjoin (Or.inr (Or.inr rfl))
  have hiC : ∀ a ∈ C, i a ∈ Algebra.adjoin k (i '' (C : Set K) ∪ {μ ^ 1 * i c, (μ ^ 1 * i c)⁻¹}) :=
    fun a ha => Algebra.subset_adjoin (Or.inl ⟨a, ha, rfl⟩)
  rw [Algebra.adjoin_le_iff]
  rintro x ((hx | ⟨_, rfl⟩) | ⟨_, rfl⟩)
  · obtain ⟨a, ha, rfl⟩ := hx
    exact hiC a (hAC ha)
  · have e : μ = (μ ^ 1 * i c) * i c⁻¹ := by
      rw [map_inv₀, pow_one, mul_assoc, mul_inv_cancel₀ hic, mul_one]
    show μ ∈ _
    have h := Subalgebra.mul_mem _ hu (hiC _ hcinv)
    rw [← e] at h; exact h
  · have e : i t ^ N / μ = i (t ^ N * c) * (μ ^ 1 * i c)⁻¹ := by
      rw [map_mul, map_pow, pow_one]; field_simp
    show i t ^ N / μ ∈ _
    rw [e]; exact Subalgebra.mul_mem _ (hiC _ hct) hu'

theorem self_mem_normalizedBlowup_torificIdeal (hB : SubalgebraSpecProperties k) {i : K →ₐ[k] K'} {μ : K'} {R' : Subalgebra k K'} (hl : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsLocalSubalgebra R')
    (hn : IsNormal R') : R' ∈ normalizedBlowup {R'} (torificIdeal i μ 1) := by
  have hwt : ∀ l, Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.weightIdeal i μ l R' ⊆ R' := fun l x hx =>
    WeightGenerators.mem_of_mem_span_of_subset (by intro y hy; exact hy.1) hx
  have htor : torificIdeal i μ 1 R' ⊆ R' := fun x hx => by
    refine WeightGenerators.mem_of_mem_span_of_subset ?_ hx
    rintro y ⟨a, ha, rfl⟩
    exact Subalgebra.prod_mem _ fun l _ => hwt _ (ha l)
  have h1 : (1 : K') ∈ torificIdeal i μ 1 R' := by
    refine Submodule.subset_span ⟨fun _ => 1, fun l => ?_, by simp⟩
    refine Submodule.subset_span ⟨one_mem R', 1, ?_⟩
    rw [Fin.val_eq_zero l]; simp
  refine ⟨R', rfl, 1, h1, one_ne_zero, _, rfl, ?_, ⟨le_rfl, subset_rfl⟩⟩
  refine hB.mid (hB.self hl) ?_ ?_
  · exact le_trans (fun x hx => Algebra.subset_adjoin (Or.inl hx)) (GoodUnderToricMapOnWall.le_normalization _)
  · refine Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizedBlowupProperties.normalization_le hB ?_ hn
    rw [Algebra.adjoin_le_iff]
    rintro x (hx | ⟨f, hf, rfl⟩)
    · exact hx
    · show f / 1 ∈ R'
      rw [div_one]; exact htor hf

theorem mul_mem_nonUnitsIn {L : Type u} [Field L] [Algebra k L] (hB : SubalgebraSpecProperties k) {R : Subalgebra k L}
    (hR : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsLocalSubalgebra R) {r x : L} (hr : r ∈ R) (hx : x ∈ nonUnitsIn R) : r * x ∈ nonUnitsIn R := by
  rw [← hB.nonU_add hR]
  have : (⟨r, hr⟩ : R) • x ∈ Submodule.span R (nonUnitsIn R) := Submodule.smul_mem _ _ (Submodule.subset_span hx)
  exact this

theorem sum_mem_nonUnitsIn {L : Type u} [Field L] [Algebra k L] (hB : SubalgebraSpecProperties k) {R : Subalgebra k L}
    (hR : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsLocalSubalgebra R) {ι : Type*} (s : Finset ι) (f : ι → L) (h : ∀ j ∈ s, f j ∈ nonUnitsIn R) :
    ∑ j ∈ s, f j ∈ nonUnitsIn R := by
  rw [← hB.nonU_add hR]
  exact Submodule.sum_mem _ (fun j hj => Submodule.subset_span (h j hj))

theorem pow_not_mem_spanIn_nonUnitsIn (hB : SubalgebraSpecProperties k) {i : K →ₐ[k] K'} {μ : K'} (hμ : μ ≠ 0) (ht : Transcendental i.fieldRange μ)
    {T R : Subalgebra k K'} {R₀ : Subalgebra k K} {c : K} (hc : c ≠ 0)
    (hTinv : IsWeightInvariant i μ T) (hT1 : ∀ (a : K) (n : ℤ), i a * μ ^ n ∈ T → a ∈ R₀)
    (hT2 : ∀ (a : K) (n : ℤ), i a * μ ^ n ∈ T → a * c ^ (-n) ∈ R₀)
    (hR₀ : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsLocalSubalgebra R₀) (hR : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsLocalSubalgebra R) (hTR : IsLocalizationOf T R) (hdom : Dominates R (R₀.map i))
    (hμR : μ ∈ R) (hν : (μ * i c)⁻¹ ∈ nonUnitsIn R) (n : ℕ) : μ ^ n ∉ spanIn R (i '' nonUnitsIn R₀) := by
  classical
  intro hn
  obtain ⟨b, hbT, hbU, hbx⟩ := (hB.span_loc hTR).1 hn
  obtain ⟨m, r, g, hsum⟩ := Submodule.mem_span_set'.1 hbx
  have hg : ∀ j, ∃ a ∈ nonUnitsIn R₀, i a = (g j : K') := fun j => (g j).2
  choose a ha hag using hg
  have hr : ∀ j, ∃ ψ : LaurentPolynomial K, WeightGenerators.laurentEval i μ hμ ψ = (r j : K') ∧
      ∀ w, WeightGenerators.laurentEval i μ hμ (AddMonoidAlgebra.single w (ψ.coeff w)) ∈ T := fun j => WeightGenerators.exists_laurentEval_eq_single_mem i μ hμ hTinv (r j).2
  choose ψ hψ hψT using hr
  have hψR : ∀ j w, (ψ j).coeff w ∈ R₀ := fun j w => hT1 _ w (by have := hψT j w; rwa [WeightGenerators.laurentEval_single] at this)
  obtain ⟨ψb, hψb, hψbT⟩ := WeightGenerators.exists_laurentEval_eq_single_mem i μ hμ hTinv hbT
  have heq : AddMonoidAlgebra.single (n : ℤ) (1 : K) * ψb = ∑ j, AddMonoidAlgebra.single 0 (a j) * ψ j := by
    apply WeightGenerators.laurentEval_injective i μ hμ ht
    rw [map_mul, WeightGenerators.laurentEval_single, hψb, map_one, one_mul, zpow_natCast, map_sum, mul_comm, ← hsum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [map_mul, WeightGenerators.laurentEval_single, zpow_zero, mul_one, hψ j, Subalgebra.smul_def, ← hag j, smul_eq_mul, mul_comm]
  have hcoef : ∀ w : ℤ, ψb.coeff w ∈ nonUnitsIn R₀ := by
    intro w
    have h1 := WeightGenerators.coeff_single_mul_add (n : ℤ) w (1 : K) ψb
    rw [one_mul, heq, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at h1
    rw [← h1]
    apply sum_mem_nonUnitsIn hB hR₀
    intro j _
    have h2 := WeightGenerators.coeff_single_mul_add 0 ((n : ℤ) + w) (a j) (ψ j)
    rw [zero_add] at h2
    rw [h2, mul_comm]
    exact mul_mem_nonUnitsIn hB hR₀ (hψR j _) (ha j)
  have hb_eq : b = ∑ w ∈ ψb.coeff.support, i (ψb.coeff w) * μ ^ w := by
    rw [← hψb, WeightGenerators.laurentEval_eq_sum_single]
    exact Finset.sum_congr rfl (fun w _ => WeightGenerators.laurentEval_single i μ hμ w _)
  have hbN : b ∈ nonUnitsIn R := by
    rw [hb_eq]
    apply sum_mem_nonUnitsIn hB hR
    intro w _
    have hiN : i (ψb.coeff w) ∈ nonUnitsIn R :=
      hdom.2 ⟨(apply_mem_map_iff i R₀ _).2 (hcoef w).1, fun hu => (hcoef w).2 ((isUnitIn_map_iff i R₀ _).1 hu)⟩
    rcases le_or_gt 0 w with hw | hw
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hw
      rw [zpow_natCast, mul_comm]
      exact mul_mem_nonUnitsIn hB hR (R.pow_mem hμR k) hiN
    · have hmonoT := hψbT w
      rw [WeightGenerators.laurentEval_single] at hmonoT
      have h2 := hT2 _ w hmonoT
      have h2R : i (ψb.coeff w * c ^ (-w)) ∈ R := hdom.1 ((apply_mem_map_iff i R₀ _).2 h2)
      have hic : i c ≠ 0 := (map_ne_zero i).2 hc
      obtain ⟨k, rfl⟩ : ∃ k : ℕ, w = -((k : ℤ) + 1) := ⟨(-w - 1).toNat, by omega⟩
      have e : i (ψb.coeff (-((k : ℤ) + 1))) * μ ^ (-((k : ℤ) + 1)) =
          i (ψb.coeff (-((k : ℤ) + 1)) * c ^ (-(-((k : ℤ) + 1)))) * ((μ * i c)⁻¹) ^ (k + 1) := by
        have e1 : μ ^ (-((k : ℤ) + 1)) = (μ ^ (k + 1))⁻¹ := by
          rw [zpow_neg]; norm_cast
        have e2 : c ^ (-(-((k : ℤ) + 1))) = c ^ (k + 1) := by
          rw [neg_neg]; norm_cast
        rw [e1, e2, map_mul, map_pow, inv_pow, mul_pow, mul_inv]
        field_simp
      rw [e]
      have hνp : ((μ * i c)⁻¹) ^ (k + 1) ∈ nonUnitsIn R := by
        rw [pow_succ]; exact mul_mem_nonUnitsIn hB hR (R.pow_mem hν.1 k) hν
      exact mul_mem_nonUnitsIn hB hR h2R hνp
  exact hbN.2 hbU

theorem exists_isUnitIn_dominates_of_pow_not_mem_spanIn (hB : SubalgebraSpecProperties k) {i : K →ₐ[k] K'} {μ : K'} {R : Subalgebra k K'} {R₀ : Subalgebra k K}
    (hμR : μ ∈ R) (hμ : μ ≠ 0) (hdom : Dominates R (R₀.map i))
    (hnot : ∀ n : ℕ, μ ^ n ∉ spanIn R (i '' nonUnitsIn R₀)) :
    ∃ G, G ∈ spec R ∧ IsUnitIn G μ ∧ Dominates G (R₀.map i) := by
  classical
  let S : Set K' := i '' nonUnitsIn R₀
  let I : Ideal R := (Submodule.span R S).comap (Algebra.linearMap R K')
  have hmemI : ∀ x : R, x ∈ I ↔ (x : K') ∈ spanIn R S := fun x => Iff.rfl
  have hdisj : Disjoint (I : Set R) (Submonoid.powers (⟨μ, hμR⟩ : R)) := by
    rw [Set.disjoint_left]
    rintro x hxI ⟨m, rfl⟩
    apply hnot m
    have := (hmemI _).1 hxI
    simpa using this
  obtain ⟨Q, hQ, hIQ, hQdisj⟩ := Ideal.exists_le_prime_disjoint I _ hdisj
  have hμQ : (⟨μ, hμR⟩ : R) ∉ Q := fun h => Set.disjoint_left.1 hQdisj h (Submonoid.mem_powers _)
  have hRG : R ≤ localizationAt R Q := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  refine ⟨localizationAt R Q, ⟨Q, hQ, rfl⟩, (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.AffineChartLocalization.isUnitIn_localizationAt_iff hQ ⟨μ, hμR⟩).2 hμQ, hdom.1.trans hRG, ?_⟩
  rintro y ⟨hy, hyU⟩
  obtain ⟨a, ha, rfl⟩ := Subalgebra.mem_map.1 hy
  have haN : a ∈ nonUnitsIn R₀ := ⟨ha, fun h => hyU ((isUnitIn_map_iff i R₀ a).2 h)⟩
  have hyR : i a ∈ R := hdom.1 hy
  have hyQ : (⟨i a, hyR⟩ : R) ∈ Q := hIQ ((hmemI _).2 (Submodule.subset_span ⟨a, haN, rfl⟩))
  exact ⟨hRG hyR, fun hu => ((Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.AffineChartLocalization.isUnitIn_localizationAt_iff hQ ⟨i a, hyR⟩).1 hu) hyQ⟩

end

section
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem exists_affineChart_boundaryIdeal_principal (A : LocalizedFrame k) {R₀ : Subalgebra k A.K} (hR₀ : R₀ ∈ A.space) :
    ∃ (A₀ : Subalgebra k A.K) (t : A.K), Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsAffineChart A₀ ∧ R₀ ∈ spec A₀ ∧ spec A₀ ⊆ A.space ∧ t ∈ A₀ ∧
      t ≠ 0 ∧ ∀ R ∈ spec A₀, A.F.π R = spanIn R {t} := by
  classical
  have hB := Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.subalgebraSpecProperties k
  have hV := Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.varietyProperties k
  obtain ⟨A₁, hA₁, hR₀A₁, hA₁X⟩ := hV.pt A.F.var hR₀
  obtain ⟨S, hSfin, hSA, ⟨f, hfS, hf0⟩, hS⟩ := A.F.idl A₁ hA₁ hA₁X
  obtain ⟨g, hg⟩ := A.pp R₀ hR₀
  have hloc₀ : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsLocalSubalgebra R₀ := (hB.spec_iff.1 hR₀A₁).1
  have hg0 : g ≠ 0 := by
    rintro rfl
    have hf : f ∈ spanIn R₀ S := Submodule.subset_span hfS
    rw [← hS R₀ hR₀A₁, hg] at hf
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hf
    exact hf0 (by rw [← hr, smul_zero])
  obtain ⟨t, htS, ht0, hSt⟩ := hB.gen_of_princ hloc₀ hg0 ((hS R₀ hR₀A₁).symm.trans hg)
  have hdiv : ∀ s ∈ S, s / t ∈ R₀ := by
    intro s hs
    have h1 : s ∈ spanIn R₀ {t} := by rw [← hSt]; exact Submodule.subset_span hs
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 h1
    have e : s / t = (r : A.K) := by
      rw [← hr, Subalgebra.smul_def, smul_eq_mul, mul_div_assoc, div_self ht0, mul_one]
    rw [e]; exact r.2
  have hlocOf := (hB.spec_iff.1 hR₀A₁).2
  have hden : ∀ s ∈ S, ∃ b ∈ A₁, IsUnitIn R₀ b ∧ b * (s / t) ∈ A₁ := by
    intro s hs
    obtain ⟨a, ha, b, hb, hbU, e⟩ := hlocOf.2 _ (hdiv s hs)
    refine ⟨b, hb, hbU, ?_⟩
    rw [e, mul_div_cancel₀ _ hbU.2.1]; exact ha
  choose! bb hbbA hbbU hbbm using hden
  set F := hSfin.toFinset with hF
  set fden := ∏ s ∈ F, bb s with hfden
  have hmemF : ∀ s, s ∈ F ↔ s ∈ S := fun s => hSfin.mem_toFinset
  have hfA : fden ∈ A₁ := Subalgebra.prod_mem _ (fun s hs => hbbA s ((hmemF s).1 hs))
  have hfU : IsUnitIn R₀ fden := by
    refine ⟨hlocOf.1 hfA, Finset.prod_ne_zero_iff.2 (fun s hs => (hbbU s ((hmemF s).1 hs)).2.1), ?_⟩
    rw [hfden, ← Finset.prod_inv_distrib]
    exact Subalgebra.prod_mem _ (fun s hs => (hbbU s ((hmemF s).1 hs)).2.2)
  obtain ⟨hA₀ch, hA₀spec⟩ := hB.away_chart hA₁ hfA hfU.2.1
  have hA₁A₀ : A₁ ≤ localizationAway A₁ fden := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hquot : ∀ s ∈ S, s / t ∈ localizationAway A₁ fden := by
    intro s hs
    refine (hB.mem_away hfA hfU.2.1).2 ⟨1, ?_⟩
    have hsF : s ∈ F := (hmemF s).2 hs
    rw [pow_one, hfden, ← Finset.mul_prod_erase F bb hsF]
    have e : (bb s * ∏ x ∈ F.erase s, bb x) * (s / t) = (∏ x ∈ F.erase s, bb x) * (bb s * (s / t)) := by ring
    rw [e]
    exact Subalgebra.mul_mem _ (Subalgebra.prod_mem _ (fun x hx => hbbA x ((hmemF x).1 (Finset.mem_of_mem_erase hx))))
      (hbbm s hs)
  refine ⟨localizationAway A₁ fden, t, hA₀ch, ?_, ?_, hA₁A₀ (hSA htS), ht0, ?_⟩
  · rw [hA₀spec]; exact ⟨hR₀A₁, hfU⟩
  · rw [hA₀spec]; exact fun R hR => hA₁X hR.1
  · intro R hR
    have hle : localizationAway A₁ fden ≤ R := le_of_mem_spec hB hR
    rw [hA₀spec] at hR
    rw [hS R hR.1]
    show (Submodule.span R S : Set A.K) = (Submodule.span R {t} : Set A.K)
    congr 1
    apply le_antisymm
    · rw [Submodule.span_le]
      intro s hs
      refine Submodule.mem_span_singleton.2 ⟨⟨s / t, hle (hquot s hs)⟩, ?_⟩
      rw [Subalgebra.smul_def]
      show s / t * t = s
      rw [div_mul_cancel₀ _ ht0]
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact Submodule.subset_span htS

theorem isLogRegular_of_dominates_of_isUnitIn (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (μ : B.K) (N : ℕ) (hcube : IsCubeOneVariable A B i μ N)
    {A₀ : Subalgebra k A.K} {t : A.K} (hA₀ : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsAffineChart A₀) (hA₀X : spec A₀ ⊆ A.space) (htA : t ∈ A₀)
    (ht0 : t ≠ 0) (hπA : ∀ R ∈ spec A₀, A.F.π R = spanIn R {t}) {R₀ : Subalgebra k A.K} (hR₀A : R₀ ∈ spec A₀)
    {R' : Subalgebra k B.K} (hR'X : R' ∈ B.space) (hgood : IsLogRegular (pullback B.space B.F.π) R')
    (hdom : Dominates R' (R₀.map i)) (hR'T : R' ∈ spec (cubeChartOfGenerator i A₀ t (fun _ : Unit => μ) (fun _ => N)))
    {c : A.K} (hc : c ≠ 0) (hcinv : c⁻¹ ∈ A₀) (hct : t ^ N * c ∈ A₀) (hu : IsUnitIn R' (μ ^ 1 * i c)) :
    IsLogRegular (pullback A.space A.F.π) R₀ := by
  classical
  have hB := Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.subalgebraSpecProperties k
  have hV := Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.varietyProperties k
  have hI := Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.idealSheafProperties k
  have hG := Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.gradedSubalgebraProperties k
  have hNF : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizationFinite k := Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.normalization_finite k
  have hNI : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizationInvariant k := Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.normalization_invariant k
  have hMu := Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.weightGradingExists k
  have hTG : GoodUnderToricMap k := Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.goodUnderToricMap k
  have hGL := invariantChartDescends k hB
  have htr : Transcendental i.fieldRange μ := hcube.indep.transcendental ()
  have hμ0 : μ ≠ 0 := by
    rintro rfl; exact htr isAlgebraic_zero
  have htop : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤ := by
    have h := hcube.gen
    rwa [Set.range_const] at h
  obtain ⟨G, hpc, -⟩ := hMu A B i μ N hcube
  obtain ⟨hEch, hEinv, hEu⟩ := NormalizedAdjoinUnit.isAffineChart_normalizedAdjoinUnit hB hNF hNI hG htr htop one_pos G hpc hA₀ hc hcinv
  have hR₀X : R₀ ∈ A.space := hA₀X hR₀A
  have hR'pt : IsPoint R' := by
    obtain ⟨A', hA', hR'A', -⟩ := hV.pt B.F.var hR'X
    exact ⟨A', hA', hR'A'⟩
  have hR'n : IsNormal R' := (hB.pt hR'pt).2.1
  have hlocR' : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsLocalSubalgebra R' := (hB.pt hR'pt).1
  have hCubeChartLe := cubeChartOfGenerator_le_normalizedAdjoinUnit (i := i) (t := t) (N := N) hB hμ0 (le_refl A₀) hc hcinv hct
  have hER' : NormalizedAdjoinUnit.normalizedAdjoinUnit i A₀ (μ ^ 1 * i c) ≤ R' := by
    refine Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizedBlowupProperties.normalization_le hB ?_ hR'n
    rw [Algebra.adjoin_le_iff]
    rintro x (⟨a, ha, rfl⟩ | hx | hx)
    · exact hdom.1 ((apply_mem_map_iff i R₀ a).2 (le_of_mem_spec hB hR₀A ha))
    · rw [Set.mem_singleton_iff.1 hx]; exact hu.1
    · rw [Set.mem_singleton_iff.1 hx]; exact hu.2.2
  have hR'E : R' ∈ spec (NormalizedAdjoinUnit.normalizedAdjoinUnit i A₀ (μ ^ 1 * i c)) := hB.mid hR'T hCubeChartLe hER'
  have hgE : i t ∈ NormalizedAdjoinUnit.normalizedAdjoinUnit i A₀ (μ ^ 1 * i c) :=
    GoodUnderToricMapOnWall.le_normalization _ (Algebra.subset_adjoin (Or.inl ⟨t, htA, rfl⟩))
  have hμE : μ ∈ NormalizedAdjoinUnit.normalizedAdjoinUnit i A₀ (μ ^ 1 * i c) := by
    have e : μ = (μ ^ 1 * i c) * i c⁻¹ := by
      rw [map_inv₀, pow_one, mul_assoc, mul_inv_cancel₀ ((map_ne_zero i).2 hc), mul_one]
    have h := Subalgebra.mul_mem _ hEu.1 (GoodUnderToricMapOnWall.le_normalization _ (Algebra.subset_adjoin (Or.inl ⟨_, hcinv, rfl⟩)))
    rw [← e] at h; exact h
  have hyE : i t ^ N / μ ∈ NormalizedAdjoinUnit.normalizedAdjoinUnit i A₀ (μ ^ 1 * i c) := by
    have hic : i c ≠ 0 := (map_ne_zero i).2 hc
    have e : i t ^ N / μ = i (t ^ N * c) * (μ ^ 1 * i c)⁻¹ := by
      rw [map_mul, map_pow, pow_one]; field_simp
    rw [e]
    exact Subalgebra.mul_mem _ (GoodUnderToricMapOnWall.le_normalization _ (Algebra.subset_adjoin (Or.inl ⟨_, hct, rfl⟩))) hEu.2.2
  have hrad : i t ∈ radicalIn (NormalizedAdjoinUnit.normalizedAdjoinUnit i A₀ (μ ^ 1 * i c)) {μ} := by
    refine ⟨hgE, N, ?_⟩
    have e : i t ^ N = (⟨i t ^ N / μ, hyE⟩ : NormalizedAdjoinUnit.normalizedAdjoinUnit i A₀ (μ ^ 1 * i c)) • μ := by
      show i t ^ N = i t ^ N / μ * μ
      rw [div_mul_cancel₀ _ hμ0]
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have hTS : IsInvariantWeightedChart i μ (NormalizedAdjoinUnit.normalizedAdjoinUnit i A₀ (μ ^ 1 * i c)) 1 c t :=
    ⟨htr, htop, one_pos, hEch, isWeightInvariant_of_isGradedSubalgebra hpc hEinv, hEu, hgE, ht0, hμE, hrad⟩
  have hπB : pullback B.space B.F.π R' = principalIdeal (i t) R' := by
    show pullback B.F.X B.F.π R' = spanIn R' {i t}
    rw [hI.pull_at B.F.var hR'X hlocR' ⟨le_rfl, subset_rfl⟩, hcube.π_eq R' hR'X,
      pullbackIdeal_eq_spanIn_image hV i A.F.var hR₀X hlocR' hdom, hπA R₀ hR₀A, spanIn_image_spanIn_singleton i hdom.1 t, spanIn_spanIn_of_le le_rfl]
  have hgood' : IsLogRegular (principalIdeal (i t)) R' := (isLogRegular_congr hπB).1 hgood
  have h2 := (hTG i μ _ 1 c t hTS R' hR'E hgood' R' (self_mem_normalizedBlowup_torificIdeal hB hlocR' hR'n)).2
  have hcm := (NormalizedAdjoinUnit.comap_normalizedAdjoinUnit_eq_and_mem_spec hB hNF hNI hG hGL htr htop one_pos G hpc hA₀ hc hcinv).2 R' hR'E
  have heq : R'.comap i = R₀ :=
    hV.dom_eq A.F.var (hA₀X hcm) hR₀X (isLocalSubalgebra_comap i hlocR') ⟨le_rfl, subset_rfl⟩ (dominates_comap_of_dominates_map i hdom)
  have hπ : pullback A.space A.F.π R₀ = principalIdeal t R₀ := by
    show pullback A.F.X A.F.π R₀ = spanIn R₀ {t}
    rw [hI.pull_self A.F.var A.F.idl hR₀X, hπA R₀ hR₀A]
  rw [heq] at h2
  exact (isLogRegular_congr hπ).2 h2
end

section
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem goodDescendsAlongCube : Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.NullCubeLocalization.GoodDescendsAlongCube k := by
  intro A B i μ N hcube R hRX hgood R₀ hR₀X hdom
  classical
  have hB := Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.subalgebraSpecProperties k
  have hV := Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.varietyProperties k
  have hG := Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.gradedSubalgebraProperties k
  have hNF : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizationFinite k := Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.normalization_finite k
  have hNI : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizationInvariant k := Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.normalization_invariant k
  have hMu := Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.weightGradingExists k
  have hCubeChartsOverChart : CubeChartsOverChart k := Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.cubeChartsOverChart k
  have hGO := Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.goodLocusIsOpen k
  have hMod := Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.modelProperties k
  have hGL := invariantChartDescends k hB
  have htr : Transcendental i.fieldRange μ := hcube.indep.transcendental ()
  have hμ0 : μ ≠ 0 := by
    rintro rfl; exact htr isAlgebraic_zero
  have htop : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤ := by
    have h := hcube.gen
    rwa [Set.range_const] at h
  obtain ⟨A₀, t, hA₀, hR₀A, hA₀X, htA, ht0, hπA⟩ := exists_affineChart_boundaryIdeal_principal A hR₀X
  have hqv : IsCubeVariables i (fun _ : Unit => μ) (fun _ => N) := ⟨fun _ => hcube.pos (), hcube.indep, hcube.gen⟩
  obtain ⟨-, hTspec, hTinvG⟩ := hCubeChartsOverChart i Unit (fun _ => μ) (fun _ => N) A.F.X A.F.π A₀ t hqv A.F.var A.F.idl hA₀
    hA₀X htA ht0 hπA
  have hMemSpecCubeChart : R ∈ spec (cubeChartOfGenerator i A₀ t (fun _ : Unit => μ) (fun _ => N)) := by
    rw [hTspec]
    exact ⟨hcube.X_eq ▸ hRX, R₀, hR₀A, hdom⟩
  have htN0 : t ^ N ≠ 0 := pow_ne_zero _ ht0
  have hνR : i t ^ N / μ ∈ R :=
    le_of_mem_spec hB hMemSpecCubeChart (GoodUnderToricMapOnWall.le_normalization _ (Algebra.subset_adjoin (Or.inr ⟨(), rfl⟩)))
  have eν : (μ * i (t ^ N)⁻¹)⁻¹ = i t ^ N / μ := by
    rw [map_inv₀, map_pow, mul_inv, inv_inv, div_eq_mul_inv, mul_comm]
  by_cases hνU : IsUnitIn R (i t ^ N / μ)
  · refine isLogRegular_of_dominates_of_isUnitIn A B i μ N hcube hA₀ hA₀X htA ht0 hπA hR₀A hRX hgood hdom hMemSpecCubeChart (c := (t ^ N)⁻¹)
      (inv_ne_zero htN0) (by rw [inv_inv]; exact A₀.pow_mem htA N)
      (by rw [mul_inv_cancel₀ htN0]; exact A₀.one_mem) ?_
    rw [pow_one, ← inv_inv (μ * i (t ^ N)⁻¹), eν]
    exact ⟨hνU.2.2, inv_ne_zero hνU.2.1, by rw [inv_inv]; exact hνU.1⟩
  · have hνN : (μ * i (t ^ N)⁻¹)⁻¹ ∈ nonUnitsIn R := by rw [eν]; exact ⟨hνR, hνU⟩
    have hRpt : IsPoint R := by
      obtain ⟨A', hA', hRA', -⟩ := hV.pt B.F.var hRX
      exact ⟨A', hA', hRA'⟩
    have hR₀pt : IsPoint R₀ := ⟨A₀, hA₀, hR₀A⟩
    have hA₀R₀ : A₀ ≤ R₀ := le_of_mem_spec hB hR₀A
    obtain ⟨Gμ, hpc, -⟩ := hMu A B i μ N hcube
    have hTinv : IsWeightInvariant i μ (cubeChartOfGenerator i A₀ t (fun _ : Unit => μ) (fun _ => N)) := by
      refine isWeightInvariant_of_isGradedSubalgebra hpc (hTinvG (Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels.trivialGrading : TorusGrading k A.K 0) Gμ
        (Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels.TrivialGrading.isGradedSubalgebra_trivialGrading A₀) ⟨0, Submodule.mem_top⟩ (fun f _ => ⟨0, ?_⟩) (fun _ => ⟨1, ?_⟩))
      · show i f ∈ (Gμ.pc 0 : Set B.K)
        rw [hpc]; exact ⟨f, by simp⟩
      · show μ ∈ (Gμ.pc 1 : Set B.K)
        rw [hpc]; exact ⟨1, by simp⟩
    have hcomap : ∀ c : A.K, c ≠ 0 → c⁻¹ ∈ A₀ → (NormalizedAdjoinUnit.normalizedAdjoinUnit i R₀ (μ ^ 1 * i c)).comap i = R₀ := by
      intro c hc hcinv
      obtain ⟨hEch, hEinv, hEu⟩ := NormalizedAdjoinUnit.isAffineChart_normalizedAdjoinUnit hB hNF hNI hG htr htop one_pos Gμ hpc hA₀ hc hcinv
      obtain ⟨-, -, -, h4⟩ := hGL A.K B.K i μ _ 1 c htr htop one_pos hEch (isWeightInvariant_of_isGradedSubalgebra hpc hEinv) hEu
      have := h4 R₀
      rwa [NormalizedAdjoinUnit.normalization_eq_self hB (hB.pt hR₀pt).2.1] at this
    have hT1 : ∀ (a : A.K) (n : ℤ), i a * μ ^ n ∈ cubeChartOfGenerator i A₀ t (fun _ : Unit => μ) (fun _ => N) → a ∈ R₀ := by
      intro a n h
      have h1 := mul_zpow_neg_mem_of_mem_normalizedAdjoinUnit hμ0 one_ne_zero (hcomap 1 one_ne_zero (by rw [inv_one]; exact A₀.one_mem))
        (cubeChartOfGenerator_le_normalizedAdjoinUnit (i := i) (t := t) (N := N) hB hμ0 hA₀R₀ one_ne_zero (by rw [inv_one]; exact R₀.one_mem)
          (by rw [mul_one]; exact R₀.pow_mem (hA₀R₀ htA) N) h)
      rwa [one_zpow, mul_one] at h1
    have hT2 : ∀ (a : A.K) (n : ℤ), i a * μ ^ n ∈ cubeChartOfGenerator i A₀ t (fun _ : Unit => μ) (fun _ => N) →
        a * ((t ^ N)⁻¹) ^ (-n) ∈ R₀ := by
      intro a n h
      exact mul_zpow_neg_mem_of_mem_normalizedAdjoinUnit hμ0 (inv_ne_zero htN0)
        (hcomap _ (inv_ne_zero htN0) (by rw [inv_inv]; exact A₀.pow_mem htA N))
        (cubeChartOfGenerator_le_normalizedAdjoinUnit (i := i) (t := t) (N := N) hB hμ0 hA₀R₀ (inv_ne_zero htN0) (by rw [inv_inv]; exact R₀.pow_mem (hA₀R₀ htA) N)
          (by rw [mul_inv_cancel₀ htN0]; exact R₀.one_mem) h)
    have hμR : μ ∈ R :=
      le_of_mem_spec hB hMemSpecCubeChart (GoodUnderToricMapOnWall.le_normalization _ (Algebra.subset_adjoin (Or.inl (Or.inr ⟨(), rfl⟩))))
    have hnot := pow_not_mem_spanIn_nonUnitsIn hB hμ0 htr (inv_ne_zero htN0) hTinv hT1 hT2 (hB.pt hR₀pt).1 (hB.pt hRpt).1
      (hB.spec_iff.1 hMemSpecCubeChart).2 hdom hμR hνN
    obtain ⟨G', hG'R, hG'U, hG'dom⟩ := exists_isUnitIn_dominates_of_pow_not_mem_spanIn hB hμR hμ0 hdom hnot
    have hG'X : G' ∈ B.space := ((hV.gen B.F.var hRX).1 hG'R).1
    have hG'good : IsLogRegular (pullback B.space B.F.π) G' := by
      obtain ⟨A', -, hRA', hA'V⟩ := (hGO B.K B.j B.F B.space (hMod.self B.F).1).1.2 R ⟨hRX, hgood⟩
      exact (hA'V (hB.trans hRA' hG'R)).2
    exact isLogRegular_of_dominates_of_isUnitIn A B i μ N hcube hA₀ hA₀X htA ht0 hπA hR₀A hG'X hG'good hG'dom (hB.trans hMemSpecCubeChart hG'R)
      one_ne_zero (by rw [inv_one]; exact A₀.one_mem) (by rw [mul_one]; exact A₀.pow_mem htA N)
      (by rwa [map_one, mul_one, pow_one])
end

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.GoodDescentAlongCube
