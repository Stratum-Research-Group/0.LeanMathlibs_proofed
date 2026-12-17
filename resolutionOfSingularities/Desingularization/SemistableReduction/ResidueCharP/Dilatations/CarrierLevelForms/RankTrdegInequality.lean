import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.UnitExponents
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.LogChartMonomialsUnitTimesTerm
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.FaceQuotientNormalDomain
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.EtaleToroidalChartLift
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts

universe u
noncomputable section
namespace Desingularization.SemistableReduction.LevelIdeals.LogChartUnitExponents

variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K] {L : FunctionFieldForm g K} {ξ : Subalgebra L.valuation.integer L.FormField}

theorem uniformizer_ne_zero : L.uniformizerForm ≠ 0 := (map_ne_zero _).2 (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ne (vk := L.valuation))

theorem exists_lattice_generators_of_isLogChartAt (D : Dilatation.MonomialData L) (hOK : D.IsAdmissible ξ) {A' : Subalgebra L.valuation.integer L.FormField} {n s m : ℕ} {t : Fin m → Fin n → g.Ebˣ} {e : Fin n → L.FormFieldˣ}
    {z : Fin s → L.FormField} (hch : IsLogChartWith L A' t e z) (hξ : ξ ∈ spec A') :
    ∃ (f : ℕ) (β : Fin f → (Fin n → ℤ)), D.r + f ≤ n ∧ (∀ j, β j ∈ unitExponents ξ e) ∧ unitExponents ξ e ≤ AddSubgroup.closure (Set.range β) := by
  classical
  set T := unitRelationGraph ξ e L.uniformizerForm D.g0 uniformizer_ne_zero hOK.g0_ne with hT
  have hx : ∀ k, ∃ a, (D.q k, a) ∈ T := fun k => by
    obtain ⟨q, _, hq0, hU⟩ := logChartMonomialsUnitTimesTerm_of_logChartFaceIdealPrime logChartFaceIdealPrime kk g _ K L A' n s m t e z hch ξ hξ (D.generatorMonomial k) (hOK.mono _ (hOK.mem k))
    have hne : monomialTerm e q ≠ 0 := mul_ne_zero ((map_ne_zero _).2 hq0) (Units.ne_zero _)
    exact ⟨q.2, q.1, _, hU, (div_mul_cancel₀ _ hne).symm⟩
  choose a ha using hx
  have hpi : (((1 : ℤ), (0 : Fin D.r → ℤ)), (0 : Fin n → ℤ)) ∈ T :=
    ⟨L.subfieldUniformizer, 1, isUnitIn_one, by rw [monomialTerm_const, one_mul]; simp only [Dilatation.laurentMonomial_mk_zero, zpow_one]; rfl⟩
  let α : Fin D.r → (Fin n → ℤ) := fun i => ∑ k, D.c i k • a k
  have hα : ∀ i, (((0 : ℤ), (Pi.single i 1 : Fin D.r → ℤ)), α i) ∈ T := fun i => by
    have h1 : (((0 : ℤ), (Pi.single i 1 : Fin D.r → ℤ)), α i) = D.n i • (((1 : ℤ), (0 : Fin D.r → ℤ)), (0 : Fin n → ℤ)) + ∑ k, D.c i k • (D.q k, a k) := by
      refine Prod.ext ?_ ?_
      · rw [hOK.rel i, Prod.fst_add, Prod.fst_sum]
        simp
      · rw [Prod.snd_add, Prod.snd_sum]
        simp [α]
    rw [h1]
    exact T.add_mem (T.zsmul_mem hpi _) (T.sum_mem fun k _ => T.zsmul_mem (ha k) _)
  refine exists_generators_of_independent_mod (unitExponents ξ e) α fun b hb => ?_
  have h2 : (((0 : ℤ), b), ∑ i, b i • α i) ∈ T := by
    have h1 : (((0 : ℤ), b), ∑ i, b i • α i) = ∑ i, b i • (((0 : ℤ), (Pi.single i 1 : Fin D.r → ℤ)), α i) := by
      refine Prod.ext (Prod.ext ?_ ?_) ?_
      · simp [Prod.fst_sum]
      · simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd]
        funext j
        simp [Finset.sum_apply, Pi.single_apply]
      · simp [Prod.snd_sum]
    rw [h1]
    exact T.sum_mem fun i _ => T.zsmul_mem (hα i) _
  obtain ⟨c, u, hu, hcu⟩ := h2
  obtain ⟨c', hc'⟩ := hb
  simp only at hcu
  have hc'0 : c' ≠ 0 := fun h => hc'.2.1 (by rw [h]; simp [monomialTerm])
  have hc0 : c ≠ 0 := fun h => Dilatation.laurentMonomial_ne_zero uniformizer_ne_zero hOK.g0_ne ((0 : ℤ), b) (by rw [hcu, h]; simp [monomialTerm])
  obtain ⟨N, hN⟩ := exists_zpow_uniformizer_mul_isUnitIn (ξ := ξ) (c / c') (div_ne_zero hc0 hc'0)
  have h3 : D.monomial (N, b) = (L.uniformizerForm ^ N * algebraMap L.E L.FormField (c / c')) * (u * monomialTerm e (c', ∑ i, b i • α i)) := by
    have : (N, b) = (N, (0 : Fin D.r → ℤ)) + ((0 : ℤ), b) := by simp
    rw [Dilatation.MonomialData.monomial, this, Dilatation.laurentMonomial_add uniformizer_ne_zero hOK.g0_ne, Dilatation.laurentMonomial_mk_zero, hcu, monomialTerm_eq_algebraMap_div_mul e c c' hc'0]
    ring
  have h4 := hOK.inj (N, b) (by rw [h3]; exact isUnitIn_mul hN (isUnitIn_mul hu hc'))
  exact (Prod.ext_iff.1 h4).2

variable {K' : Type u} [Field K'] [Algebra kk K'] {ρ : ξ →+* K'}

def residuePreimageField (hρ : IsResidueMap L ξ ρ) (M : IntermediateField kk K') : Subalgebra L.valuation.integer L.FormField where
  carrier := {v | ∃ h : v ∈ ξ, ρ ⟨v, h⟩ ∈ M}
  mul_mem' := fun {v w} ⟨h1, m1⟩ ⟨h2, m2⟩ => ⟨ξ.mul_mem h1 h2, by
    have : (⟨v * w, ξ.mul_mem h1 h2⟩ : ξ) = ⟨v, h1⟩ * ⟨w, h2⟩ := rfl
    rw [this, map_mul]; exact M.mul_mem m1 m2⟩
  add_mem' := fun {v w} ⟨h1, m1⟩ ⟨h2, m2⟩ => ⟨ξ.add_mem h1 h2, by
    have : (⟨v + w, ξ.add_mem h1 h2⟩ : ξ) = ⟨v, h1⟩ + ⟨w, h2⟩ := rfl
    rw [this, RingHom.map_add]; exact M.add_mem m1 m2⟩
  algebraMap_mem' := fun c => ⟨ξ.algebraMap_mem c, by
    have : (⟨algebraMap L.valuation.integer L.FormField c, ξ.algebraMap_mem c⟩ : ξ) = algebraMap L.valuation.integer ξ c := rfl
    rw [this, hρ.compat]; exact M.algebraMap_mem _⟩

theorem inv_mem_of_isUnitIn_of_mem (hρ : IsResidueMap L ξ ρ) (M : IntermediateField kk K') {v : L.FormField} (hU : IsUnitIn ξ v) (hv : v ∈ residuePreimageField hρ M) : v⁻¹ ∈ residuePreimageField hρ M := by
  obtain ⟨h, m⟩ := hv
  refine ⟨hU.2.2, ?_⟩
  have h1 : ρ ⟨v, h⟩ * ρ ⟨v⁻¹, hU.2.2⟩ = 1 := by
    rw [← map_mul, ← map_one ρ]; congr 1; exact Subtype.ext (mul_inv_cancel₀ hU.2.1)
  rw [eq_inv_of_mul_eq_one_right h1]
  exact M.inv_mem m

def unitExponentsWithResidueIn (hρ : IsResidueMap L ξ ρ) (M : IntermediateField kk K') {n : ℕ} (e : Fin n → L.FormFieldˣ) : AddSubgroup (Fin n → ℤ) where
  carrier := {a | ∃ c : L.E, IsUnitIn ξ (monomialTerm e (c, a)) ∧ monomialTerm e (c, a) ∈ residuePreimageField hρ M}
  zero_mem' := ⟨1, by rw [monomialTerm_one]; exact isUnitIn_one, by rw [monomialTerm_one]; exact (residuePreimageField hρ M).one_mem⟩
  add_mem' := fun ⟨c, h, m⟩ ⟨c', h', m'⟩ => ⟨c * c', by rw [monomialTerm_mul]; exact isUnitIn_mul h h', by rw [monomialTerm_mul]; exact (residuePreimageField hρ M).mul_mem m m'⟩
  neg_mem' := fun ⟨c, h, m⟩ => ⟨c⁻¹, by rw [monomialTerm_inv]; exact isUnitIn_inv h, by rw [monomialTerm_inv]; exact inv_mem_of_isUnitIn_of_mem hρ M h m⟩

theorem trdeg_residueField_le (hv : IsInClosedFiber L ξ) (hρ : IsResidueMap L ξ ρ) {A' : Subalgebra L.valuation.integer L.FormField} {n s m : ℕ} {t : Fin m → Fin n → g.Ebˣ} {e : Fin n → L.FormFieldˣ}
    {z : Fin s → L.FormField} (hch : IsLogChartWith L A' t e z) (hξ : ξ ∈ spec A') {f : ℕ} (β : Fin f → (Fin n → ℤ)) (hβ : ∀ j, β j ∈ unitExponents ξ e)
    (hcl : unitExponents ξ e ≤ AddSubgroup.closure (Set.range β)) : Algebra.trdeg kk K' ≤ ((f + s : ℕ) : Cardinal.{u}) := by
  classical
  obtain ⟨hPA, hEt⟩ := hch.2.2.1
  have hloc := (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_iff.1 hξ).2
  have hAξ := hloc.1
  have hβ' : ∀ j, ∃ c : L.E, IsUnitIn ξ (monomialTerm e (c, β j)) := hβ
  choose c hc using hβ'
  let y : Fin f → K' := fun j => ρ ⟨monomialTerm e (c j, β j), (hc j).1⟩
  have hz : ∀ i, z i ∈ ξ := fun i => hAξ (hPA (MonomialResidues.coordinate_mem_logChartAlgebra i))
  let ζ : Fin s → K' := fun i => ρ ⟨z i, hz i⟩
  let x : Fin (f + s) → K' := Fin.append y ζ
  set M := IntermediateField.adjoin kk (Set.range x) with hM
  have hyM : ∀ j, y j ∈ M := fun j => IntermediateField.subset_adjoin _ _ ⟨Fin.castAdd s j, Fin.append_left _ _ _⟩
  have hζM : ∀ i, ζ i ∈ M := fun i => IntermediateField.subset_adjoin _ _ ⟨Fin.natAdd f i, Fin.append_right _ _ _⟩
  have hH : unitExponents ξ e ≤ unitExponentsWithResidueIn hρ M e := hcl.trans ((AddSubgroup.closure_le _).2 (by
    rintro _ ⟨j, rfl⟩; exact ⟨c j, hc j, (hc j).1, hyM j⟩))
  have hP : logChartAlgebra L t e z ≤ residuePreimageField hρ M := by
    refine Algebra.adjoin_le ?_
    rintro v ((⟨q, hq, rfl⟩ | ⟨i, rfl⟩) | ⟨i, _⟩)
    · have hmem : monomialTerm e q ∈ ξ := hAξ (hPA (MonomialResidues.monomialTerm_mem_logChartAlgebra hq))
      by_cases hU : IsUnitIn ξ (monomialTerm e q)
      · obtain ⟨c', hc'U, hc'M⟩ := hH ⟨q.1, hU⟩
        have hc'0 : c' ≠ 0 := fun h => hc'U.2.1 (by rw [h]; simp [monomialTerm])
        have hr : monomialTerm e q = algebraMap L.E L.FormField (q.1 / c') * monomialTerm e (c', q.2) := monomialTerm_eq_algebraMap_div_mul e q.1 c' hc'0 q.2
        have hUr : IsUnitIn ξ (algebraMap L.E L.FormField (q.1 / c')) := by
          have : algebraMap L.E L.FormField (q.1 / c') = monomialTerm e q * (monomialTerm e (c', q.2))⁻¹ := by
            rw [hr, mul_assoc, mul_inv_cancel₀ hc'U.2.1, mul_one]
          rw [this]; exact isUnitIn_mul hU (isUnitIn_inv hc'U)
        have hval := MonomialResidues.valuation_eq_one_of_isUnitIn hv hUr
        rw [hr]
        exact (residuePreimageField hρ M).mul_mem ((residuePreimageField hρ M).algebraMap_mem ⟨q.1 / c', hval.le⟩) hc'M
      · exact ⟨hmem, by rw [(hρ.ker ⟨_, hmem⟩).2 ⟨hmem, hU⟩]; exact M.zero_mem⟩
    · exact ⟨hz i, hζM i⟩
    · exact i.elim0
  let _ : Algebra (logChartAlgebra L t e z) A' := (Subalgebra.inclusion hPA).toRingHom.toAlgebra
  have : Algebra.Etale (logChartAlgebra L t e z) A' := hEt
  let φ : A' →+* K' := ρ.comp (Subalgebra.inclusion hAξ).toRingHom
  have hint : ∀ a : A', IsIntegral M (φ a) := isIntegral_of_etale (logChartAlgebra L t e z) A' kk K' M φ (fun p => by
    obtain ⟨h, hm⟩ := hP p.2
    exact hm)
  refine trdeg_le_of_isAlgebraic_adjoin kk K' x fun w => ?_
  obtain ⟨fξ, rfl⟩ := hρ.surj w
  obtain ⟨a, ha, b, hb, hbU, hab⟩ := hloc.2 fξ fξ.2
  have h1 : ρ fξ = φ ⟨a, ha⟩ * (φ ⟨b, hb⟩)⁻¹ := by
    have hb0 : φ ⟨b, hb⟩ ≠ 0 := (MonomialResidues.ne_zero_iff_isUnitIn hρ ⟨b, hAξ hb⟩).2 hbU
    rw [eq_mul_inv_iff_mul_eq₀ hb0, show φ ⟨b, hb⟩ = ρ ⟨b, hAξ hb⟩ from rfl, show φ ⟨a, ha⟩ = ρ ⟨a, hAξ ha⟩ from rfl, ← map_mul]
    congr 1
    exact Subtype.ext (by
      show (fξ : L.FormField) * b = a
      rw [hab, div_mul_cancel₀ _ hbU.2.1])
  rw [h1]
  exact (hint _).isAlgebraic.mul (hint _).isAlgebraic.inv

theorem rank_add_trdeg_le_numCoords (g : RankOneBase kk) : Dilatation.RankAddTrdegLe g := by
  intro X D hOK hH
  obtain ⟨A', ⟨n, s, m, t, e, z, hch⟩, hξ, _⟩ := hH.set.gok.lg X.ξ hH.set.memG
  obtain ⟨f, β, hle, hβ, hcl⟩ := exists_lattice_generators_of_isLogChartAt D hOK hch hξ
  have h1 := trdeg_residueField_le hH.set.str.1 hH.res hch hξ β hβ hcl
  have h2 := (BlowupCharts.EtaleLogChart.algebraicIndependent_of_logMonomialsLinearIndependent hch.2.2.2).lift_cardinalMk_le_trdeg
  have h3 : ((n + s : ℕ) : Cardinal.{u}) ≤ Algebra.trdeg X.L.E X.L.FormField := by simpa using h2
  calc (D.r : Cardinal.{u}) + Algebra.trdeg kk X.K' ≤ (D.r : Cardinal.{u}) + ((f + s : ℕ) : Cardinal.{u}) := by gcongr
    _ = ((D.r + f + s : ℕ) : Cardinal.{u}) := by push_cast; ring
    _ ≤ ((n + s : ℕ) : Cardinal.{u}) := by exact_mod_cast (by omega : D.r + f + s ≤ n + s)
    _ ≤ _ := h3

end Desingularization.SemistableReduction.LevelIdeals.LogChartUnitExponents
