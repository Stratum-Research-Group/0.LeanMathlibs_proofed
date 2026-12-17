import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.EtaleHorizontalCut
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.EtaleToroidalChartLift
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.TranscendenceDegreeBound
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ChartAlgebraFiniteness
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.PointDimensionFormula
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.EtaleOfRangeEq
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.FieldSubalgebraReduction
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.DimensionFormulaFiniteType
noncomputable section
open scoped BigOperators NNReal TensorProduct
open scoped IntermediateField.algebraAdjoinAdjoin
namespace Desingularization.SemistableReduction.LevelIdeals.LogChartDimension
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups IsLocalRing
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem algebraMap_mem_of_isLogChart {π : IdealSheaf vk K} {A' : Subalgebra vk.integer K} {c' d : ℕ} {y : Fin c' → K} {W : Fin d → K}
    (h : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsLogChart π A' (r := 0) (fun i => i.elim0) Set.univ y W (1, 0)) (c : k) : algebraMap k K c ∈ A' := by
  obtain ⟨-, -, ⟨hPA, -⟩, -⟩ := h
  apply hPA
  apply Algebra.subset_adjoin
  refine Or.inl (Or.inl ⟨(c, 0), Set.mem_univ _, ?_⟩)
  simp [monomialTerm]

theorem algebraicIndependent_of_logMonomialsLinearIndependent {c' d : ℕ} {y : Fin c' → K} {W : Fin d → K}
    (h : LogMonomialsLinearIndependent (k := k) (r := 0) (fun i => i.elim0) (Set.univ : Set (k × (Fin 0 → ℤ))) y W) :
    AlgebraicIndependent k (Sum.elim y W) := by
  classical
  let τ : ((Fin c' ⊕ Fin d) →₀ ℕ) → (Fin 0 → ℤ) × ((Fin c' ⊕ Fin d) →₀ ℕ) := fun m => (0, m)
  have hτ : Function.Injective τ := fun m m' hmm => congrArg Prod.snd hmm
  have hli := LinearIndependent.comp h τ hτ
  rw [algebraicIndependent_iff]
  intro p hp
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq'] at hp
  have h0 := (linearIndependent_iff'.1 hli) p.support (fun m => p.coeff m) (by
    rw [← hp]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Algebra.smul_def]
    congr 1
    simp [τ, laurentMonomial, Finsupp.prod_fintype])
  ext m
  by_cases hm : m ∈ p.support
  · simpa using h0 m hm
  · simpa using MvPolynomial.notMem_support_iff.1 hm

end


section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem trdeg_eq_of_isLogChart {π : IdealSheaf vk K} {A' : Subalgebra vk.integer K} {c' d : ℕ} {y : Fin c' → K} {W : Fin d → K}
    (h : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsLogChart π A' (r := 0) (fun i => i.elim0) Set.univ y W (1, 0)) :
    Algebra.trdeg k K = ((c' + d : ℕ) : Cardinal.{u}) := by
  classical
  obtain ⟨hA, -, ⟨hPA, hEt⟩, hLI, -⟩ := h
  set P := monoidTermAlgebra (vk := vk) (r := 0) (fun i => i.elim0) (Set.univ : Set (k × (Fin 0 → ℤ))) y W with hPdef
  have hai := algebraicIndependent_of_logMonomialsLinearIndependent hLI
  set x : Fin c' ⊕ Fin d → K := Sum.elim y W with hx
  set E := IntermediateField.adjoin k (Set.range x)
  let _ : Algebra P A' := (Subalgebra.inclusion hPA).toRingHom.toAlgebra
  have : Algebra.Etale P A' := hEt
  have : Algebra.FormallyUnramified P A' := inferInstance
  have : IsFractionRing A' K := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.isFractionRing_of_isFractionSubalgebra hA.2.1
  have : Algebra.FormallyUnramified A' K := Algebra.FormallyUnramified.of_isLocalization (nonZeroDivisors A')
  have : IsScalarTower P A' K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hPK : Algebra.FormallyUnramified P K := Algebra.FormallyUnramified.comp P A' K
  have : Algebra.FiniteType vk.integer A' := (Subalgebra.fg_iff_finiteType A').1 hA.1
  have : Algebra.EssFiniteType A' K := Algebra.EssFiniteType.of_isLocalization K (nonZeroDivisors A')
  have hoK : Algebra.EssFiniteType vk.integer K := Algebra.EssFiniteType.comp vk.integer A' K
  have hPE : P ≤ E.toSubalgebra.restrictScalars vk.integer := by
    refine Algebra.adjoin_le ?_
    rintro z ((⟨q, -, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · have : monomialTerm (fun i : Fin 0 => i.elim0) q = algebraMap k K q.1 := by simp [monomialTerm]
      rw [this]; exact E.algebraMap_mem q.1
    · exact IntermediateField.subset_adjoin _ _ (Set.mem_range_self (f := x) (Sum.inl i))
    · exact IntermediateField.subset_adjoin _ _ (Set.mem_range_self (f := x) (Sum.inr i))
  let _ : Algebra P E := ((algebraMap P K).codRestrict E fun z => hPE z.2).toAlgebra
  have : IsScalarTower P E K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.FormallyUnramified E K := Algebra.FormallyUnramified.of_restrictScalars P E K
  have : IsScalarTower vk.integer E K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.EssFiniteType E K := Algebra.EssFiniteType.of_comp vk.integer E K
  have hsep : Algebra.IsSeparable E K := (Algebra.FormallyUnramified.iff_isSeparable E K).1 inferInstance
  have halg : Algebra.IsAlgebraic E K := inferInstance
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range x)) K :=
    Algebra.IsAlgebraic.trans (Algebra.adjoin k (Set.range x)) E K
  have hTranscendenceBasis : IsTranscendenceBasis k x := hai.isTranscendenceBasis_iff_isAlgebraic.2 this
  have hc := hTranscendenceBasis.lift_cardinalMk_eq_trdeg
  rw [Cardinal.mk_fintype] at hc
  simp only [Fintype.card_sum, Fintype.card_fin, Cardinal.lift_natCast, Cardinal.lift_uzero] at hc
  exact hc.symm

end


section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem exists_ringKrullDim_add_trdeg_eq (hB : SpecLocalizationProperties vk) (R : Subalgebra vk.integer K) [IsLocalRing R] (n : ℕ) {A : Subalgebra vk.integer K} (hA : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A)
    (hRA : R ∈ spec A) (hn : Algebra.trdeg k K = n) (hk : ∀ c : k, algebraMap k K c ∈ R)
    {K' : Type u} [Field K'] [Algebra k K'] (ρ : R →ₐ[vk.integer] K') (hρ : IsResidueMap R ρ) :
    ∃ h d : ℕ, IsNoetherianRing R ∧ ringKrullDim R = h ∧ Algebra.trdeg k K' = d ∧ h + d = n := by
  classical
  have hAR : A ≤ R := ((hB.spec_iff).1 hRA).2.1
  have hAB : A ≤ (Algebra.adjoin k (A : Set K)).restrictScalars vk.integer :=
    fun a ha => (Algebra.subset_adjoin ha : a ∈ Algebra.adjoin k (A : Set K))
  have hBR' : ∀ x, x ∈ Algebra.adjoin k (A : Set K) → x ∈ R := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x h => exact hAR h
    | algebraMap c => exact hk c
    | add x y _ _ h1 h2 => exact R.add_mem h1 h2
    | mul x y _ _ h1 h2 => exact R.mul_mem h1 h2
  have hBR : (Algebra.adjoin k (A : Set K)).restrictScalars vk.integer ≤ R := fun x hx => hBR' x hx
  obtain ⟨T, hT⟩ := hA.1
  have hTA : (T : Set K) ⊆ A := fun t ht => hT ▸ (Algebra.subset_adjoin ht : t ∈ Algebra.adjoin vk.integer (T : Set K))
  have hAle : A ≤ (Algebra.adjoin k (T : Set K)).restrictScalars vk.integer := by
    rw [← hT]
    exact Algebra.adjoin_le fun t ht => (Algebra.subset_adjoin ht : t ∈ Algebra.adjoin k (T : Set K))
  have hfg : (Algebra.adjoin k (A : Set K)).FG :=
    ⟨T, le_antisymm (Algebra.adjoin_mono hTA)
      (Algebra.adjoin_le fun a ha => (hAle ha : a ∈ Algebra.adjoin k (T : Set K)))⟩
  have hRB := hB.mid hRA hAB hBR
  set B' := Algebra.adjoin k (A : Set K) with hB'
  have hfrac : ∀ z : K, ∃ a ∈ B', ∃ b ∈ B', z = a / b := fun z => by
    obtain ⟨a, ha, b, hb, -, rfl⟩ := hA.2.1 z
    exact ⟨a, hAB ha, b, hAB hb, rfl⟩
  obtain ⟨p, hp, -, -, hl⟩ := hB.atPrime hBR hRB
  letI : Algebra k (B'.restrictScalars vk.integer) :=
    ((algebraMap k K).codRestrict (B'.restrictScalars vk.integer) fun c => B'.algebraMap_mem c).toAlgebra
  letI : Algebra k R := ((algebraMap k K).codRestrict R hk).toAlgebra
  letI : Algebra (B'.restrictScalars vk.integer) R := (Subalgebra.inclusion hBR).toRingHom.toAlgebra
  haveI : IsScalarTower k (B'.restrictScalars vk.integer) R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower k (B'.restrictScalars vk.integer) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.FiniteType k B' := (Subalgebra.fg_iff_finiteType B').1 hfg
  let eBB : B' ≃ₐ[k] (B'.restrictScalars vk.integer) :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  haveI : Algebra.FiniteType k (B'.restrictScalars vk.integer) := Algebra.FiniteType.equiv inferInstance eBB
  haveI : IsFractionRing (B'.restrictScalars vk.integer) K :=
    IsFractionRing.of_field (B'.restrictScalars vk.integer) K fun z => by
      obtain ⟨a, ha, b, hb, rfl⟩ := hfrac z
      exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩
  haveI := hp
  haveI : IsLocalization.AtPrime R p := hl
  obtain ⟨h, d, hh, hd, hs⟩ := DimensionAtPoints.exists_ringKrullDim_add_trdeg_residueField_eq k (Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.LogChart.dimensionFormulaFiniteType (vk := vk) k) (B'.restrictScalars vk.integer) R K p n hn
  haveI : IsNoetherianRing (B'.restrictScalars vk.integer) := Algebra.FiniteType.isNoetherianRing k _
  haveI : IsNoetherianRing R := IsLocalization.isNoetherianRing p.primeCompl R inferInstance
  let ρk : R →ₐ[k] K' :=
    { toFun := ρ
      map_one' := map_one ρ
      map_mul' := map_mul ρ
      map_zero' := map_zero ρ
      map_add' := map_add ρ
      commutes' := fun c => Desingularization.SemistableReduction.LevelSubrings.FieldSubalgebra.residueMap_algebraMap hk ρ c }
  have hker : maximalIdeal R = RingHom.ker ρk := by
    ext x
    rw [mem_maximalIdeal, mem_nonunits_iff, RingHom.mem_ker]
    show ¬ IsUnit x ↔ ρ x = 0
    rw [hρ.2 x, hB.isU_iff]
  let e : ResidueField R ≃ₐ[k] K' :=
    (Ideal.quotientEquivAlgOfEq k hker).trans (Ideal.quotientKerAlgEquivOfSurjective (f := ρk) hρ.1)
  exact ⟨h, d, inferInstance, hh, by rw [← e.trdeg_eq, hd], hs⟩

end


section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

def residuesOutsideCut {ξ : Subalgebra vk.integer K} (ρ : ξ →ₐ[vk.integer] K') {c c' d : ℕ} {y : Fin c' → K} {W : Fin d → K} (b : Fin c ↪ Fin c')
    (hy : ∀ j, y j ∈ ξ) (hW : ∀ i, W i ∈ ξ) : ({j : Fin c' // j ∉ Set.range b} ⊕ Fin d) → K' :=
  Sum.elim (fun j => ρ ⟨y j.1, hy j.1⟩) (fun i => ρ ⟨W i, hW i⟩)

theorem isAlgebraic_adjoin_residuesOutsideCut (hB : SpecLocalizationProperties vk) {ξ : Subalgebra vk.integer K} {ρ : ξ →ₐ[vk.integer] K'} (hρ : IsResidueMap ξ ρ) {π : IdealSheaf vk K}
    {A' : Subalgebra vk.integer K} {c c' d : ℕ} {y : Fin c' → K} {W : Fin d → K} (b : Fin c ↪ Fin c')
    (h : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsLogChart π A' (r := 0) (fun i => i.elim0) Set.univ y W (1, 0)) (hξA : ξ ∈ spec A')
    (hcut : ∀ l, y (b l) ∈ nonunitsIn ξ) (hy : ∀ j, y j ∈ ξ) (hW : ∀ i, W i ∈ ξ) :
    Algebra.IsAlgebraic (Algebra.adjoin k (Set.range (residuesOutsideCut ρ b hy hW))) K' := by
  classical
  have hkA := algebraMap_mem_of_isLogChart h
  obtain ⟨-, -, ⟨hPA, hEt⟩, -⟩ := h
  obtain ⟨-, hAξ, hfr⟩ := hB.spec_iff.1 hξA
  have hkξ : ∀ c : k, algebraMap k K c ∈ ξ := fun c => hAξ (hkA c)
  set F := residuesOutsideCut ρ b hy hW with hF
  set M := IntermediateField.adjoin k (Set.range F)
  set P := monoidTermAlgebra (vk := vk) (r := 0) (fun i => i.elim0) (Set.univ : Set (k × (Fin 0 → ℤ))) y W with hPdef
  let _ : Algebra P A' := (Subalgebra.inclusion hPA).toRingHom.toAlgebra
  have : Algebra.Etale P A' := hEt
  let φ : A' →+* K' := ρ.toRingHom.comp (Subalgebra.inclusion hAξ).toRingHom
  have hφ : ∀ a : A', φ a = ρ ⟨a, hAξ a.2⟩ := fun _ => rfl
  have key : ∀ z (hz : z ∈ P), ρ ⟨z, hAξ (hPA hz)⟩ ∈ M := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      rcases hz with (⟨q, -, rfl⟩ | ⟨j, rfl⟩) | ⟨i, rfl⟩
      · have e : monomialTerm (fun i : Fin 0 => i.elim0) q = algebraMap k K q.1 := by simp [monomialTerm]
        have : ρ ⟨monomialTerm (fun i : Fin 0 => i.elim0) q, hAξ (hPA (Algebra.subset_adjoin (Or.inl (Or.inl ⟨q, Set.mem_univ _, rfl⟩))))⟩ =
            algebraMap k K' q.1 := by
          rw [← Desingularization.SemistableReduction.LevelSubrings.FieldSubalgebra.residueMap_algebraMap hkξ ρ q.1]; congr 1; exact Subtype.ext e
        rw [this]; exact M.algebraMap_mem _
      · by_cases hj : j ∈ Set.range b
        · obtain ⟨l, rfl⟩ := hj
          have : ρ ⟨y (b l), hAξ (hPA (Algebra.subset_adjoin (Or.inl (Or.inr ⟨b l, rfl⟩))))⟩ = 0 :=
            (hρ.2 _).2 (hcut l).2
          rw [this]; exact M.zero_mem
        · exact IntermediateField.subset_adjoin _ _ ⟨Sum.inl ⟨j, hj⟩, rfl⟩
      · exact IntermediateField.subset_adjoin _ _ ⟨Sum.inr i, rfl⟩
    | algebraMap r =>
      have : ρ ⟨algebraMap vk.integer K r, hAξ (hPA (P.algebraMap_mem r))⟩ = algebraMap vk.integer K' r := ρ.commutes r
      rw [this]
      exact M.algebraMap_mem (r : k)
    | add x w hx hw ihx ihw =>
      have : ρ ⟨x + w, hAξ (hPA (P.add_mem hx hw))⟩ = ρ ⟨x, hAξ (hPA hx)⟩ + ρ ⟨w, hAξ (hPA hw)⟩ := by
        rw [← map_add]; rfl
      rw [this]; exact M.add_mem ihx ihw
    | mul x w hx hw ihx ihw =>
      have : ρ ⟨x * w, hAξ (hPA (P.mul_mem hx hw))⟩ = ρ ⟨x, hAξ (hPA hx)⟩ * ρ ⟨w, hAξ (hPA hw)⟩ := by
        rw [← map_mul]; rfl
      rw [this]; exact M.mul_mem ihx ihw
  have hint : ∀ a : A', IsIntegral M (φ a) :=
    Desingularization.SemistableReduction.LevelIdeals.LogChartUnitExponents.isIntegral_of_etale P A' k K' M φ (fun p => key p.1 p.2)
  have halg : ∀ z : K', IsAlgebraic M z := by
    intro z
    obtain ⟨x, rfl⟩ := hρ.1 z
    obtain ⟨a, ha, s, hs, hsU, hx⟩ := hfr x x.2
    have hs0 : ρ ⟨s, hAξ hs⟩ ≠ 0 := fun h0 => ((hρ.2 _).1 h0) hsU
    have hxs : ρ x * ρ ⟨s, hAξ hs⟩ = ρ ⟨a, hAξ ha⟩ := by
      rw [← map_mul]; congr 1; apply Subtype.ext
      show (x : K) * s = a
      rw [hx, div_mul_cancel₀ _ hsU.2.1]
    have e : ρ x = φ ⟨a, ha⟩ * (φ ⟨s, hs⟩)⁻¹ := by
      rw [hφ, hφ, ← hxs, mul_inv_cancel_right₀ hs0]
    rw [e]
    exact (hint _).isAlgebraic.mul (hint _).isAlgebraic.inv
  exact ⟨fun z => IntermediateField.isAlgebraic_adjoin_iff.1 (halg z)⟩

end


section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem maximalIdeal_eq_span_of_nonunitsIn_eq_span (hB : SpecLocalizationProperties vk) (ξ : Subalgebra vk.integer K) [IsLocalRing ξ] {c : ℕ} (z : Fin c → K) (hz : ∀ l, z l ∈ ξ)
    (hN : nonunitsIn ξ = span ξ (Set.range z)) : maximalIdeal ξ = Ideal.span (Set.range fun l => (⟨z l, hz l⟩ : ξ)) := by
  have hmap : Submodule.map (Algebra.linearMap ξ K) (Ideal.span (Set.range fun l => (⟨z l, hz l⟩ : ξ))) =
      Submodule.span ξ (Set.range z) := by
    rw [Ideal.span, Submodule.map_span, ← Set.range_comp]; rfl
  have hiff : ∀ x : ξ, x ∈ Ideal.span (Set.range fun l => (⟨z l, hz l⟩ : ξ)) ↔ (x : K) ∈ span ξ (Set.range z) := by
    intro x
    rw [span, SetLike.mem_coe, ← hmap, Submodule.mem_map]
    constructor
    · intro hx; exact ⟨x, hx, rfl⟩
    · rintro ⟨w, hw, hwx⟩
      have : w = x := Subtype.ext hwx
      exact this ▸ hw
  ext x
  rw [mem_maximalIdeal, mem_nonunits_iff, hiff, ← hN]
  constructor
  · intro hx; exact ⟨x.2, fun hU => hx ((hB.isU_iff x).1 hU)⟩
  · intro hx hU; exact hx.2 ((hB.isU_iff x).2 hU)

theorem ringKrullDim_le_of_maximalIdeal_eq_span_range (ξ : Subalgebra vk.integer K) [IsLocalRing ξ] [IsNoetherianRing ξ] {c : ℕ} (g : Fin c → ξ)
    (hm : maximalIdeal ξ = Ideal.span (Set.range g)) : ringKrullDim ξ ≤ c := by
  refine (ringKrullDim_le_spanFinrank_maximalIdeal ξ).trans ?_
  have h1 : (Set.range g).ncard ≤ c := by
    rw [← Set.image_univ]
    refine (Set.ncard_image_le Set.finite_univ).trans ?_
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have h2 := Submodule.spanFinrank_span_le_ncard_of_finite (R := ξ) (Set.finite_range g)
  rw [hm]
  exact_mod_cast h2.trans h1

theorem card_compl_range_add {c c' : ℕ} (b : Fin c ↪ Fin c') : Fintype.card {j : Fin c' // j ∉ Set.range b} + c = c' := by
  classical
  have h1 := Fintype.card_subtype_compl (fun j : Fin c' => j ∈ Set.range b)
  have h2 : Fintype.card {j : Fin c' // j ∈ Set.range b} = c := by
    have h4 := Set.card_range_of_injective b.injective
    exact (Fintype.card_congr (Equiv.refl _)).trans (h4.trans (Fintype.card_fin c))
  have h3 : c ≤ c' := by simpa using Fintype.card_le_of_embedding b
  rw [Fintype.card_fin] at h1
  rw [h1, h2]; omega

end


section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem ringKrullDim_le_ncard_of_maximalIdeal_eq_span (ξ : Subalgebra vk.integer K) [IsLocalRing ξ] [IsNoetherianRing ξ] (s : Set ξ) (hs : s.Finite)
    (hm : maximalIdeal ξ = Ideal.span s) : ringKrullDim ξ ≤ s.ncard := by
  refine (ringKrullDim_le_spanFinrank_maximalIdeal ξ).trans ?_
  have h2 := Submodule.spanFinrank_span_le_ncard_of_finite (R := ξ) hs
  rw [hm]
  exact_mod_cast h2

theorem isMinimalGeneratingSystem_of_ringKrullDim_eq (hB : SpecLocalizationProperties vk) (ξ : Subalgebra vk.integer K) [IsLocalRing ξ] [IsNoetherianRing ξ] {c : ℕ} (z : Fin c → K)
    (hz : ∀ l, z l ∈ ξ) (hN : nonunitsIn ξ = span ξ (Set.range z)) (hdim : ringKrullDim ξ = c) : IsMinimalGeneratingSystem ξ z := by
  classical
  refine ⟨hN, fun g hg hsq l0 => ?_⟩
  by_contra hl0
  have hU : IsUnitIn ξ (g l0) := by
    by_contra hU; exact hl0 ⟨hg l0, hU⟩
  set Z : Fin c → ξ := fun l => ⟨z l, hz l⟩ with hZ
  set G : Fin c → ξ := fun l => ⟨g l, hg l⟩ with hG
  have hm := maximalIdeal_eq_span_of_nonunitsIn_eq_span hB ξ z hz hN
  set f := (Algebra.ofId ξ K).toLinearMap with hf
  have hmap : Submodule.map f (maximalIdeal ξ) = Submodule.span ξ (nonunitsIn ξ) := by
    rw [hm, Ideal.span, Submodule.map_span, ← Set.range_comp, hN, span, Submodule.span_eq]; rfl
  have ht : (∑ l, G l * Z l) ∈ maximalIdeal ξ * maximalIdeal ξ := by
    have h1 : (∑ l, g l * z l) ∈ Submodule.map f (maximalIdeal ξ * maximalIdeal ξ) := by
      rw [Submodule.map_mul, hmap]; exact hsq
    obtain ⟨w, hw, hwe⟩ := Submodule.mem_map.1 h1
    have : w = ∑ l, G l * Z l := by
      apply Subtype.ext
      rw [show (w : K) = ∑ l, g l * z l from hwe]
      simp [hG, hZ]
    exact this ▸ hw
  set S0 : Set ξ := Z '' (Set.univ \ {l0}) with hS0
  have hsub : maximalIdeal ξ ≤ Ideal.span S0 := by
    have hfg : (maximalIdeal ξ).FG := IsNoetherian.noetherian _
    refine Submodule.le_of_le_smul_of_le_jacobson_bot hfg
      (by rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]) ?_
    conv_lhs => rw [hm]
    rw [Ideal.span, Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    by_cases hl : l = l0
    · subst hl
      obtain ⟨u, hu⟩ : IsUnit (G l) := (hB.isU_iff _).1 hU
      have e : Z l = ↑u⁻¹ * ((∑ m, G m * Z m) - ∑ m ∈ Finset.univ.erase l, G m * Z m) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l), add_sub_cancel_right, ← hu, ← mul_assoc, Units.inv_mul, one_mul]
      change Z l ∈ (Ideal.span S0 ⊔ maximalIdeal ξ • maximalIdeal ξ : Ideal ξ)
      rw [e]
      refine Ideal.mul_mem_left _ _ (Submodule.sub_mem _ (Submodule.mem_sup_right ?_) (Submodule.mem_sup_left ?_))
      · rw [Ideal.smul_eq_mul]; exact ht
      · exact Ideal.sum_mem _ fun m hm => Ideal.mul_mem_left _ _
          (Ideal.subset_span ⟨m, ⟨Set.mem_univ _, fun h => Finset.ne_of_mem_erase hm h⟩, rfl⟩)
    · exact Submodule.mem_sup_left (Ideal.subset_span ⟨l, ⟨Set.mem_univ _, fun h => hl h⟩, rfl⟩)
  have hm2 : maximalIdeal ξ = Ideal.span S0 := by
    refine le_antisymm hsub (Ideal.span_le.2 ?_)
    rintro _ ⟨l, -, rfl⟩
    rw [SetLike.mem_coe, hm]; exact Ideal.subset_span ⟨l, rfl⟩
  have hle := ringKrullDim_le_ncard_of_maximalIdeal_eq_span ξ S0 (Set.toFinite _) hm2
  have hc1 : S0.ncard + 1 ≤ c := by
    have h1 : S0.ncard ≤ (Set.univ \ {l0} : Set (Fin c)).ncard := Set.ncard_image_le (Set.toFinite _)
    have h2 := Set.ncard_diff_singleton_add_one (Set.mem_univ l0) (Set.toFinite _)
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at h2
    omega
  rw [hdim] at hle
  have : c ≤ S0.ncard := by exact_mod_cast hle
  omega

theorem isMinimalGeneratingSystem_comp_equiv {ξ : Subalgebra vk.integer K} {n c : ℕ} (y : Fin c → K) (e : Fin n ≃ Fin c) (h : IsMinimalGeneratingSystem ξ y) :
    IsMinimalGeneratingSystem ξ (y ∘ e) := by
  refine ⟨by rw [h.1, EquivLike.range_comp], fun g hg hs l => ?_⟩
  have hsum : ∑ l, (g ∘ e.symm) l * y l = ∑ m, g m * (y ∘ e) m := by
    rw [← Equiv.sum_comp e (fun l => (g ∘ e.symm) l * y l)]; simp [Function.comp]
  have := h.2 (g ∘ e.symm) (fun l => hg _) (by rw [hsum]; exact hs) (e l)
  simpa using this

end

end Desingularization.SemistableReduction.LevelIdeals.LogChartDimension
