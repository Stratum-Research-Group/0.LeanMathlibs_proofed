import Desingularization.FunctorialResolution.ChartChainConditions
import Desingularization.FunctorialResolution.EquivariantResolution.Defs
import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.FiberPointConstruction.EtaleValuationBounds
import Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.GoodPointsFromValuationData
import Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.BoundedElements
import Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.GeneratorImages
import Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.RefinedCharts
import Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.FamilyData
import Desingularization.FunctorialResolution.FormalTubes.HahnNorm.Basic
import Desingularization.FunctorialResolution.GoodSetups.BaseChangeBasics
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.JetBasisChangeIdeal
import Desingularization.FunctorialResolution.JetTubes.JetSetup.BlowupChartsAndJetPoints
import Desingularization.FunctorialResolution.JetTubes.JetSetup.Defs
import Desingularization.FunctorialResolution.JetTubes.JetSetup.FormalPoints
import Desingularization.FunctorialResolution.NormalizedChartConditions
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.BigradedReesAlgebra
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.SmoothPairIndependence.EvaluationNorms
import Desingularization.FunctorialResolution.SmoothPairIndependence.MaximalNormGenerators
import Desingularization.NormalizedBlowupModels.ToricLogRegularity
namespace Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.NormalizedIdealsAtPoints
universe u

section

noncomputable section

set_option maxHeartbeats 800000 in
theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.normalizedIdeals_eq_at_point (k : Type u) [Field k] [PerfectField k] {A K : Type u} [CommRing A] [Algebra k A]
    [CommRing K] [Algebra A K] [Algebra.FiniteType k A] {Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K} {𝔈 : Submodule A K} {𝔞 IS : Ideal A}
    (hR : _root_.Desingularization.FunctorialResolution.GoodSetups.IsReesDatum Q 𝔈 IS) {q m : ℕ} [IsDomain (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal q)] (S : _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup k A K Q q m) (hI : S.groupoidIdeal ≤ S.jetData.basisChangeIdeal k)
    {ι : Type} (Ach : ι → Subalgebra k S.AmbientFunctionField) (J : _root_.Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField) (d : ℕ) (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A K)
    (hPsi : _root_.Desingularization.FunctorialResolution.NormInvariantUnderGroupoid S Ach J) (hC : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.IsRegularChain 𝔞 𝔈 IS C)
    (hJN : _root_.Desingularization.FunctorialResolution.GeneratorNormsMatchSections S Ach J d (fun i : (Σ i, Fin (C.centerCount i)) => C.secondChartAlgebra i.1 i.2) (fun i => Set.range (C.jetGenerator i.1 i.2)))
    {B KB : Type u} [CommRing B] [Algebra k B] [Algebra.FiniteType k B] [CommRing KB] [Algebra B KB]
    (P : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.SmoothPair k A K Q 𝔞 IS B KB) (β : Fin P.relativeDimension → B)
    (hβ₁ : (MvPolynomial.eval₂Hom (P.firstMap : A →+* B) β).Etale) (hβ₂ : (MvPolynomial.eval₂Hom (P.secondMap : A →+* B) β).Etale)
    (i : Fin C.chartCount) (l : Fin (C.centerCount i)) (i' : Fin C.chartCount) (l' : Fin (C.centerCount i')) (Dv : Subalgebra B KB)
    (hD₁ : ∀ f ∈ C.secondChartAlgebra i l, P.firstFractionMap f ∈ Dv) (hD₂ : ∀ f ∈ C.secondChartAlgebra i' l', P.secondFractionMap f ∈ Dv)
    (hDic : ∀ z : KB, IsIntegral Dv z → z ∈ Dv) (κ : Type u) [Field κ] [Algebra k κ] (hκ : IsAlgClosed κ)
    (η : Dv →+* _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ) (hηk : ∀ c : k, η (algebraMap B Dv (algebraMap k B c)) = algebraMap k (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ) c)
    {u : K} {g : A} (hu : u ∈ 𝔈) (hg : g ∈ IS)
    (hT : ∀ z : Dv, (z : KB) = P.firstFractionMap (algebraMap A K g * (u * (u * algebraMap A K g) * Ring.inverse (C.chartGenerator i))) →
      η z ≠ 0) :
    sSup ((fun z : Dv => _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (η z)) '' {z | (z : KB) ∈ P.firstFractionMap '' Set.range (C.jetGenerator i l)}) =
      sSup ((fun z : Dv => _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (η z)) '' {z | (z : KB) ∈ P.secondFractionMap '' Set.range (C.jetGenerator i' l')}) := by
  classical
  have hQ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData Q 𝔈 IS := hR.2.2.1
  have hQIS : Q.baseIdeal = IS := hQ.1
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  haveI : IsArtinianRing K := hR.1
  obtain ⟨hspan, hcu, hnn, hJG, -, ⟨e₁, he₁⟩, ⟨e, he⟩, -, -⟩ := hC.1
  have hnnX : ∀ i l, C.centerGenerator i l ∈ C.chartAlgebra i := fun i l => (hnn i l).1
  have hnnU : ∀ i l, IsUnit (C.centerGenerator i l) := fun i l => IsArtinianRing.isUnit_of_mem_nonZeroDivisors (hnn i l).2
  have hJX : ∀ i l l', C.jetGenerator i l l' ∈ C.secondChartAlgebra i l := fun i l l' => (hJG i l l').1
  have hφ₁ : ∀ x : A, P.firstFractionMap (algebraMap A K x) = algebraMap B KB (P.firstMap x) := fun x => RingHom.congr_fun P.isBaseChange_first.1 x
  have hφ₂ : ∀ x : A, P.secondFractionMap (algebraMap A K x) = algebraMap B KB (P.secondMap x) := fun x => RingHom.congr_fun P.isBaseChange_second.1 x
  have hB₁ := @_root_.Desingularization.FunctorialResolution.GoodSetups.isBaseChange_properties A K B KB _ _ _ _ _ _ (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.algebraOfRingHom (P.firstMap : A →+* B)) P.firstFractionMap Q P.baseData P.isBaseChange_first
  have hB₂ := @_root_.Desingularization.FunctorialResolution.GoodSetups.isBaseChange_properties A K B KB _ _ _ _ _ _ (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.algebraOfRingHom (P.secondMap : A →+* B)) P.secondFractionMap Q P.baseData P.isBaseChange_second
  have hQB₁ : ∀ ν, P.baseData.piece ν = Submodule.span B (P.firstFractionMap '' (Q.piece ν : Set K)) := hB₁.2.1
  have hQB₂ : ∀ ν, P.baseData.piece ν = Submodule.span B (P.secondFractionMap '' (Q.piece ν : Set K)) := hB₂.2.1
  set ρ : K := u * algebraMap A K g * Ring.inverse (C.chartGenerator i) with hρ
  set r : KB := P.firstFractionMap ρ with hr
  have hm₁ : ∀ ν x, x ∈ Q.piece ν → _root_.Desingularization.FunctorialResolution.FiberPointConstruction.totalPower r ν * P.firstFractionMap x ∈ Dv := by
    intro ν x hx
    have := hD₁ _ (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.mem_refinedChart_of_mem_chart C i l (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.ratio_mul_mem_chart hQ C hspan i hu hg ν hx))
    rwa [map_mul, map_pow] at this
  have hmQB : ∀ ν z, z ∈ P.baseData.piece ν → _root_.Desingularization.FunctorialResolution.FiberPointConstruction.totalPower r ν * z ∈ Dv := by
    intro ν z hz
    rw [hQB₁ ν] at hz
    exact _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.mul_mem_of_mem_span (fun x hx => hm₁ ν x hx) hz
  have hm₂ : ∀ ν x, x ∈ Q.piece ν → _root_.Desingularization.FunctorialResolution.FiberPointConstruction.totalPower r ν * P.secondFractionMap x ∈ Dv := fun ν x hx => hmQB ν _ (hB₂.1 ν x hx)
  let g₀ : B →+* _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ := η.comp (algebraMap B Dv)
  have huM : u ∈ Q.piece (1, 0) := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.mem_reesDegree_one_zero hQ hu
  have hru : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.totalPower r (1, 0) * P.firstFractionMap u ∈ Dv := hm₁ (1, 0) u huM
  have hT' : g₀ (P.firstMap g) * η ⟨_, hru⟩ ≠ 0 := by
    show η (algebraMap B Dv (P.firstMap g)) * η ⟨_, hru⟩ ≠ 0
    rw [← map_mul]
    refine hT _ ?_
    simp only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, _root_.Desingularization.FunctorialResolution.FiberPointConstruction.totalPower, hr, hρ, pow_one, zero_add]
    rw [← hφ₁, ← map_pow, ← map_mul, ← map_mul]
    congr 1; ring
  have hga : g₀ (P.firstMap g) ≠ 0 := left_ne_zero_of_mul hT'
  have hua : η ⟨_, hru⟩ ≠ 0 := right_ne_zero_of_mul hT'
  obtain ⟨σ, hσ, hσm⟩ := _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.exists_generator_of_max_norm g₀ P.firstMap IS (IsNoetherian.noetherian IS)
  obtain ⟨σ₂, hσ₂, hσ₂m⟩ := _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.exists_generator_of_max_norm g₀ P.secondMap IS (IsNoetherian.noetherian IS)
  set t : _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ := g₀ (P.firstMap σ) with ht
  have hpos : 0 < _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (g₀ (P.firstMap g)) :=
    lt_of_le_of_ne (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_nonneg _) (fun h => hga (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_eq_zero_iff.1 h.symm))
  have ht0 : 0 < _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm t := hpos.trans_le (hσm _ (Ideal.mem_map_of_mem _ hg))
  have htne : t ≠ 0 := fun h => by rw [h, _root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_zero] at ht0; exact lt_irrefl _ ht0
  have hσ₂eq : _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (g₀ (P.secondMap σ₂)) = _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm t :=
    le_antisymm (hσm _ (by rw [P.map_center_eq]; exact Ideal.mem_map_of_mem _ hσ₂))
      (hσ₂m _ (by rw [← P.map_center_eq]; exact Ideal.mem_map_of_mem _ hσ))
  obtain ⟨G, hG⟩ := hR.2.2.2.2.2.2.2.1 (1, 0)
  have hGM : ∀ x ∈ (G : Set K), x ∈ Q.piece (1, 0) := fun x hx => hG ▸ Submodule.subset_span hx
  let f : K → ℝ := fun x => if h : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.totalPower r (1, 0) * P.firstFractionMap x ∈ Dv then _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (η ⟨_, h⟩) else 0
  have hfv : ∀ x (hx : x ∈ Q.piece (1, 0)), f x = _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (η ⟨_, hm₁ _ x hx⟩) := fun x hx => dif_pos (hm₁ _ x hx)
  obtain ⟨γ, hγG, hγmax⟩ := (insert 0 G).exists_max_image f (Finset.insert_nonempty 0 G)
  have hγM : γ ∈ Q.piece (1, 0) := by
    rcases Finset.mem_insert.1 hγG with h | h
    · rw [h]; exact Submodule.zero_mem _
    · exact hGM γ h
  set c : _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ := η ⟨_, hm₁ _ γ hγM⟩ with hcdef
  have Bd₁M : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.ValuationBounded P.firstFractionMap Dv η (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.totalPower r (1, 0)) (Q.piece (1, 0)) (_root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm c) := by
    rw [← hG]
    refine _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.valuationBounded_span P.firstMap hφ₁ (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_nonneg _) (fun x hx => ⟨hm₁ _ x (hGM x hx), ?_⟩)
    have := hγmax x (Finset.mem_insert_of_mem hx)
    rwa [hfv x (hGM x hx), hfv γ hγM] at this
  have bdQB : ∀ z ∈ P.baseData.piece (1, 0), ∃ h : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.totalPower r (1, 0) * z ∈ Dv, _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (η ⟨_, h⟩) ≤ _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm c := fun z hz =>
    _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.exists_bound_of_mem_span (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_nonneg _) Bd₁M (by rw [← hQB₁]; exact hz)
  have Bd₂M : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.ValuationBounded P.secondFractionMap Dv η (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.totalPower r (1, 0)) (Q.piece (1, 0)) (_root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm c) := fun x hx => bdQB _ (hB₂.1 _ x hx)
  have hc0 : 0 < _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm c :=
    (lt_of_le_of_ne (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_nonneg _) (fun h => hua (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_eq_zero_iff.1 h.symm))).trans_le (Bd₁M u huM).2
  have hcne : c ≠ 0 := fun h => by rw [h, _root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_zero] at hc0; exact lt_irrefl _ hc0
  let N : ℕ × ℕ → _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ := fun ν => c ^ (ν.1 + ν.2) * t ^ ν.2
  have hN : ∀ ν, N ν ≠ 0 := fun ν => mul_ne_zero (pow_ne_zero _ hcne) (pow_ne_zero _ htne)
  have h0 : N 0 = 1 := by simp [N]
  have hadd : ∀ ν ν', N (ν + ν') = N ν * N ν' := by
    intro ν ν'; simp only [N, Prod.fst_add, Prod.snd_add]; ring
  have hnN : ∀ ν, _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (N ν) = _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm c ^ (ν.1 + ν.2) * _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm t ^ ν.2 := by
    intro ν; simp only [N, _root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_mul, _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.evaluationNorm_pow]
  have hdivG : ∀ (φ : K →+* KB) (a : A →+* B) (hφ : ∀ x : A, φ (algebraMap A K x) = algebraMap B KB (a x))
      (hM : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.ValuationBounded φ Dv η (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.totalPower r (1, 0)) (Q.piece (1, 0)) (_root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm c))
      (hIS : ∀ s ∈ IS, _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (η (algebraMap B Dv (a s))) ≤ _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm t)
      (hm : ∀ ν x, x ∈ Q.piece ν → _root_.Desingularization.FunctorialResolution.FiberPointConstruction.totalPower r ν * φ x ∈ Dv),
      ∀ ν x (hx : x ∈ Q.piece ν), N ν ∣ η ⟨_root_.Desingularization.FunctorialResolution.FiberPointConstruction.totalPower r ν * φ x, hm ν x hx⟩ := by
    intro φ a hφ hM hIS hm ν x hx
    have hE : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.ValuationBounded φ Dv η (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.totalPower r (1, 0)) 𝔈 (_root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm c) := fun y hy => hM y (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.mem_reesDegree_one_zero hQ hy)
    have hW := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.valuationBounded_mul (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.valuationBounded_pow a hφ hE (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_nonneg _) (ν.1 + ν.2))
      (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.valuationBounded_pow a hφ (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.valuationBounded_ofIdeal a hφ IS hIS) (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_nonneg _) ν.2) (pow_nonneg (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_nonneg _) _)
    rw [one_pow, mul_one, ← hnN] at hW
    obtain ⟨h1, h2⟩ := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.dvd_of_isIntegralOverSubmodule hDic (hN ν) (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.valuationBounded_pow a hφ hW (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_nonneg _)) ((_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.mem_piece_iff hQ ν x).1 hx)
    have ew : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.totalPower r (1, 0) ^ (ν.1 + ν.2) = _root_.Desingularization.FunctorialResolution.FiberPointConstruction.totalPower r ν := by simp [_root_.Desingularization.FunctorialResolution.FiberPointConstruction.totalPower]
    have e2 : (⟨_root_.Desingularization.FunctorialResolution.FiberPointConstruction.totalPower r ν * φ x, hm ν x hx⟩ : Dv) = ⟨_, h1⟩ :=
      Subtype.ext (show _root_.Desingularization.FunctorialResolution.FiberPointConstruction.totalPower r ν * φ x = _root_.Desingularization.FunctorialResolution.FiberPointConstruction.totalPower r (1, 0) ^ (ν.1 + ν.2) * φ x by rw [ew])
    rw [e2]; exact h2
  have hIS₁ : ∀ s ∈ IS, _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (η (algebraMap B Dv (P.firstMap s))) ≤ _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm t := fun s hs => hσm _ (Ideal.mem_map_of_mem _ hs)
  have hIS₂ : ∀ s ∈ IS, _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (η (algebraMap B Dv (P.secondMap s))) ≤ _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm t := fun s hs =>
    hσm _ (by rw [P.map_center_eq]; exact Ideal.mem_map_of_mem _ hs)
  have hdiv₁ := hdivG P.firstFractionMap P.firstMap hφ₁ Bd₁M hIS₁ hm₁
  have hdiv₂ := hdivG P.secondFractionMap P.secondMap hφ₂ Bd₂M hIS₂ hm₂
  rcases (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_le_one t).lt_or_eq with ht1 | ht1
  swap
  · have hσ₂1 : _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (g₀ (P.secondMap σ₂)) = 1 := by rw [hσ₂eq, ht1]
    rw [_root_.Desingularization.FunctorialResolution.SmoothPairIndependence.sSup_norm_image_generators_eq_one P.firstMap P.firstFractionMap hφ₁ Dv η (C.secondChartAlgebra i l) (C.jetGenerator i l) (hJX i l) hD₁ e σ
        (he i l _ (Ideal.pow_mem_pow hσ e)) ht1,
      _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.sSup_norm_image_generators_eq_one P.secondMap P.secondFractionMap hφ₂ Dv η (C.secondChartAlgebra i' l') (C.jetGenerator i' l') (hJX i' l') hD₂ e σ₂
        (he i' l' _ (Ideal.pow_mem_pow hσ₂ e)) hσ₂1]
  · have hN10 : N (0 + 1, 0) = c := by simp [N]
    have hN01 : N (0, 0 + 1) = c * t := by simp [N]
    have htv : η (algebraMap B Dv (P.firstMap σ)) = t := rfl
    have hσγ : algebraMap A K σ * γ ∈ Q.piece (0, 0 + 1) := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.algebraMap_mul_mem_reesDegree_zero_one hQ hγM hσ
    have hgood₁ : ∃ (n n' : ℕ) (m₁ m₂ : K) (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1))
        (u₁ u₂ : (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)ˣ), η ⟨_root_.Desingularization.FunctorialResolution.FiberPointConstruction.totalPower r _ * P.firstFractionMap m₁, hm₁ _ _ h₁⟩ = u₁ * N (n + 1, 0) ∧
          η ⟨_root_.Desingularization.FunctorialResolution.FiberPointConstruction.totalPower r _ * P.firstFractionMap m₂, hm₁ _ _ h₂⟩ = u₂ * N (0, n' + 1) := by
      refine ⟨0, 0, γ, _, hγM, hσγ, 1, 1, ?_, ?_⟩
      · rw [hN10, Units.val_one, one_mul]
      · have e : (⟨_root_.Desingularization.FunctorialResolution.FiberPointConstruction.totalPower r (0, 0 + 1) * P.firstFractionMap (algebraMap A K σ * γ), hm₁ _ _ hσγ⟩ : Dv) =
            algebraMap B Dv (P.firstMap σ) * ⟨_, hm₁ _ γ hγM⟩ :=
          Subtype.ext (by simp only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, map_mul, hφ₁, _root_.Desingularization.FunctorialResolution.FiberPointConstruction.totalPower]; ring)
        rw [e, map_mul, htv, hN01, Units.val_one, one_mul, mul_comm]
    obtain ⟨h1, mm, hmm, hle⟩ := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.exists_attained_bound_of_mem_span (φ := P.secondFractionMap) (Dv := Dv) (η := η) (M := Q.piece (1, 0))
      (r := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.totalPower r (1, 0)) (fun x hx => hm₂ _ x hx) (z := P.firstFractionMap γ) (by rw [← hQB₂]; exact hB₁.1 _ γ hγM)
    have hmeq : _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (η ⟨_, hm₂ _ mm hmm⟩) = _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm c := le_antisymm (Bd₂M mm hmm).2 hle
    obtain ⟨w₁, hw₁⟩ := _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.exists_unit_mul_of_norm_eq hcne hmeq
    obtain ⟨w₂, hw₂⟩ := _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.exists_unit_mul_of_norm_eq htne hσ₂eq
    have hw₂' : η (algebraMap B Dv (P.secondMap σ₂)) = w₂ * t := hw₂
    have hσm2 : algebraMap A K σ₂ * mm ∈ Q.piece (0, 0 + 1) := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.algebraMap_mul_mem_reesDegree_zero_one hQ hmm hσ₂
    have hgood₂ : ∃ (n n' : ℕ) (m₁ m₂ : K) (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1))
        (u₁ u₂ : (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)ˣ), η ⟨_root_.Desingularization.FunctorialResolution.FiberPointConstruction.totalPower r _ * P.secondFractionMap m₁, hm₂ _ _ h₁⟩ = u₁ * N (n + 1, 0) ∧
          η ⟨_root_.Desingularization.FunctorialResolution.FiberPointConstruction.totalPower r _ * P.secondFractionMap m₂, hm₂ _ _ h₂⟩ = u₂ * N (0, n' + 1) := by
      refine ⟨0, 0, mm, _, hmm, hσm2, w₁, w₁ * w₂, ?_, ?_⟩
      · rw [hN10]; exact hw₁
      · have e : (⟨_root_.Desingularization.FunctorialResolution.FiberPointConstruction.totalPower r (0, 0 + 1) * P.secondFractionMap (algebraMap A K σ₂ * mm), hm₂ _ _ hσm2⟩ : Dv) =
            algebraMap B Dv (P.secondMap σ₂) * ⟨_, hm₂ _ mm hmm⟩ :=
          Subtype.ext (by simp only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, map_mul, hφ₂, _root_.Desingularization.FunctorialResolution.FiberPointConstruction.totalPower]; ring)
        rw [e, map_mul, hw₂', hw₁, hN01, Units.val_mul]; ring
    obtain ⟨P₁, hP₁⟩ := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.exists_fiberPoint_of_divisibility Q Dv.toSubring P.firstFractionMap η (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.totalPower r) N (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.totalPower_zero r) (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.totalPower_add r) hN h0 hadd hm₁ hdiv₁
      hgood₁
    obtain ⟨P₂, hP₂⟩ := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.exists_fiberPoint_of_divisibility Q Dv.toSubring P.secondFractionMap η (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.totalPower r) N (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.totalPower_zero r) (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.totalPower_add r) hN h0 hadd hm₂ hdiv₂
      hgood₂
    have hk : ∀ (φ : K →+* KB) (a : A →ₐ[k] B) (_ : ∀ x : A, φ (algebraMap A K x) = algebraMap B KB (a x)) (c' : k)
        (h : φ (algebraMap A K (algebraMap k A c')) ∈ Dv.toSubring), η ⟨_, h⟩ = algebraMap k (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ) c' := by
      intro φ a hφ c' h
      have e : (⟨_, h⟩ : Dv) = algebraMap B Dv (algebraMap k B c') :=
        Subtype.ext (show φ (algebraMap A K (algebraMap k A c')) = algebraMap B KB (algebraMap k B c') by
          rw [hφ, AlgHom.commutes])
      rw [e]; exact hηk c'
    have hNt : ∀ n n', N (n, n' + 1) * η ⟨1, Dv.one_mem⟩ = t * N (n + 1, n') := by
      intro n n'
      rw [show (⟨1, Dv.one_mem⟩ : Dv) = 1 from rfl, map_one, mul_one]
      simp only [N]; ring
    have hG₁ := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.goodPoint_of_valuation_data Q Dv.toSubring P.firstFractionMap η (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.totalPower r) N S (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.totalPower_zero r) hN h0 hm₁ P₁ hP₁ 1 Dv.one_mem (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.totalPower_succ_left r) t
      hNt (hk P.firstFractionMap P.firstMap hφ₁) ht0 ht1
    have hG₂ := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.goodPoint_of_valuation_data Q Dv.toSubring P.secondFractionMap η (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.totalPower r) N S (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.totalPower_zero r) hN h0 hm₂ P₂ hP₂ 1 Dv.one_mem (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.totalPower_succ_left r) t
      hNt (hk P.secondFractionMap P.secondMap hφ₂) ht0 ht1
    have hTK : ρ ^ 2 * C.chartGenerator i = algebraMap A K g * (u * (u * algebraMap A K g) * Ring.inverse (C.chartGenerator i)) := by
      rw [hρ, show (u * algebraMap A K g * Ring.inverse (C.chartGenerator i)) ^ 2 * C.chartGenerator i = u * (u * algebraMap A K g) *
        Ring.inverse (C.chartGenerator i) * algebraMap A K g * (Ring.inverse (C.chartGenerator i) * C.chartGenerator i) by ring,
        Ring.inverse_mul_cancel _ (hcu i), mul_one]
      ring
    have hc₁ : ∀ h : r ^ 2 * P.firstFractionMap (C.chartGenerator i) ∈ Dv, η ⟨_, h⟩ ≠ 0 := fun h =>
      hT _ (show r ^ 2 * P.firstFractionMap (C.chartGenerator i) = _ by rw [hr, ← map_pow, ← map_mul, hTK])
    have hgl₁ := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.normalizedGenerator_image_ne_zero C i l (hnnU i l) (he₁ i) P.firstFractionMap Dv η hD₁ hg (fun h => by
      have e : (⟨_, h⟩ : Dv) = algebraMap B Dv (P.firstMap g) :=
        Subtype.ext (show P.firstFractionMap (algebraMap A K g) = algebraMap B KB (P.firstMap g) from hφ₁ g)
      rw [e]; exact hga)
    have hO₁ := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.fiberPointOver_of_valuation_data Q Dv.toSubring P.firstFractionMap η (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.totalPower r) N hN hm₁ P₁ hP₁ (C.secondChartAlgebra i l) hD₁
      (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.exists_bounded_repr hQ C hspan hcu hnnX hnnU P.firstFractionMap Dv η r i l hD₁ hm₁ hc₁ hgl₁)
    have hzD : r ^ 2 * P.firstFractionMap (C.chartGenerator i) ∈ Dv := by
      have := hm₁ (1, 1) _ (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.generator_mem_reesDegree_one_one hQ C hspan i); simpa [_root_.Desingularization.FunctorialResolution.FiberPointConstruction.totalPower] using this
    have hc₂ := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.generator_image_ne_zero hQ C hspan hcu i' l' P.secondFractionMap Dv η r hD₂
      (fun x hx => by have := hm₂ (1, 1) x hx; simpa [_root_.Desingularization.FunctorialResolution.FiberPointConstruction.totalPower] using this) (z := P.firstFractionMap (C.chartGenerator i))
      (by rw [← hQB₂]; exact hB₁.1 _ _ (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.generator_mem_reesDegree_one_one hQ C hspan i)) hzD (hc₁ hzD)
    have hgl₂ := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.normalizedGenerator_image_ne_zero C i' l' (hnnU i' l') (he₁ i') P.secondFractionMap Dv η hD₂ hσ₂ (fun h => by
      have e : (⟨_, h⟩ : Dv) = algebraMap B Dv (P.secondMap σ₂) :=
        Subtype.ext (show P.secondFractionMap (algebraMap A K σ₂) = algebraMap B KB (P.secondMap σ₂) from hφ₂ σ₂)
      rw [e]
      intro h0
      have h3 : _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (η (algebraMap B Dv (P.secondMap σ₂))) = _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm t := hσ₂eq
      rw [h0, _root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_zero] at h3
      exact (ne_of_lt ht0) h3)
    have hO₂ := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.fiberPointOver_of_valuation_data Q Dv.toSubring P.secondFractionMap η (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.totalPower r) N hN hm₂ P₂ hP₂ (C.secondChartAlgebra i' l') hD₂
      (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.exists_bounded_repr hQ C hspan hcu hnnX hnnU P.secondFractionMap Dv η r i' l' hD₂ hm₂ hc₂ hgl₂)
    obtain ⟨i₀, y₁, hy₁, hS₁⟩ := hJN ⟨i, l⟩ κ hκ P₁ t _ hG₁ hO₁
    obtain ⟨i₁, y₂, hy₂, hS₂⟩ := hJN ⟨i', l'⟩ κ hκ P₂ t _ hG₂ hO₂
    have hIY : ∀ x ∈ Q.baseIdeal.map P.firstMap, t ∣ η (algebraMap B Dv x) := by
      rw [hQIS]; intro x hx; exact (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.dvd_iff_hahnNorm_le htne).2 (hσm x hx)
    obtain ⟨ε, e1, e2, e3, e4, e5⟩ := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.exists_valuation_bound_of_etale_pair S hI P.firstMap P.secondMap P.firstFractionMap P.secondFractionMap P.baseData P.isBaseChange_first P.isBaseChange_second P.relativeDimension β hβ₁ hβ₂ Dv η t ht0
      ht1 hIY (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.totalPower r) (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.totalPower_zero r) N hN h0 hm₁ hm₂ P₁ P₂ hP₁ hP₂ hG₁ hG₂
    have hEq := hPsi κ hκ P₁ P₂ t ε hG₁ hG₂ e1 e2 e3 e4 e5 i₀ y₁ i₁ y₂ hy₁ hy₂
    have hS₁' : sSup ((fun f : C.secondChartAlgebra i l => _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (η ⟨P.firstFractionMap f, hD₁ f.1 f.2⟩)) ''
        {f | (f : K) ∈ Set.range (C.jetGenerator i l)}) =
        _root_.Desingularization.FunctorialResolution.setNorm y₁ {a : Ach i₀ | (a : S.AmbientFunctionField) ∈ _root_.Desingularization.FunctorialResolution.EquivariantResolution.globalSections J (Ach i₀)} ^ d := hS₁
    have hS₂' : sSup ((fun f : C.secondChartAlgebra i' l' => _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (η ⟨P.secondFractionMap f, hD₂ f.1 f.2⟩)) ''
        {f | (f : K) ∈ Set.range (C.jetGenerator i' l')}) =
        _root_.Desingularization.FunctorialResolution.setNorm y₂ {a : Ach i₁ | (a : S.AmbientFunctionField) ∈ _root_.Desingularization.FunctorialResolution.EquivariantResolution.globalSections J (Ach i₁)} ^ d := hS₂
    have e₁ := _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.norm_image_eq_image P.firstFractionMap Dv η (C.secondChartAlgebra i l) hD₁ (Set.range (C.jetGenerator i l))
      (by rintro _ ⟨m, rfl⟩; exact hJX i l m)
    have e₂ := _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.norm_image_eq_image P.secondFractionMap Dv η (C.secondChartAlgebra i' l') hD₂ (Set.range (C.jetGenerator i' l'))
      (by rintro _ ⟨m, rfl⟩; exact hJX i' l' m)
    rw [← e₁, ← e₂, hS₁', hS₂']
    exact congrArg (· ^ d) hEq

end

end

end Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.NormalizedIdealsAtPoints
