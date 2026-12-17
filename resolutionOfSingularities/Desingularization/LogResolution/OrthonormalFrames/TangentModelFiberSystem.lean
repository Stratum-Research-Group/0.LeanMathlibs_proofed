import Desingularization.LogResolution.OrthonormalFrames.TaylorMapVirtualCoordinates
import Desingularization.LogResolution.OrthonormalFrames.FlagTaylorSeriesMap
import Desingularization.LogResolution.ContractionFlows.RelativePBasisSeparability
import Desingularization.LogResolution.OrthonormalFrames.CardLtResidueField
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.TaylorCoordinates
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : TangentModelData p ι t j} {hj : j ≤ n}
  {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {E : BigIsometricExtension k P}

lemma pointEmbedding_mem_completedFirstVarsField (L : FieldTower S₀ hj w₀ E) (h : S₀.M) : L.η h ∈ L.KKj := by
  have := L.O_le ⟨S₀.Φ h, (L.O_eq _).2 ⟨_, S₀.vc.contr h⟩⟩
  rwa [L.ξ_L h _ rfl] at this

lemma hasseDeriv_eq_zero_of_varsSubset {σ : Type} [Fintype σ] {R : Type u} [NormedField R] {S : Set σ}
    {f : MvPowerSeries σ R} (hf : Desingularization.NonarchimedeanAnalysis.VarsSubset S f) (I : σ →₀ ℕ) (m : σ) (hm : m ∈ I.support) (hmS : m ∉ S) :
    hasseDeriv I f = 0 := by
  ext J
  show (∏ s, ((J s + I s).choose (I s) : R)) * coeff (J + I) f = 0
  by_cases h : coeff (J + I) f = 0
  · rw [h, mul_zero]
  · exfalso
    apply hmS
    apply hf _ h m
    rw [Finsupp.mem_support_iff] at hm ⊢
    simp only [Finsupp.coe_add, Pi.add_apply]
    omega

theorem exists_taylorMap_and_tangentModelData_isFiberSystem [Fact p.Prime] [CharP k p] [PerfectField k] (hExistsUniqueTaylorMap : FiberSystems.ExistsUniqueTaylorMap.{u} p) (hFG : FiberSystems.GenericTaylorFiberSystem.{u} k p)
    (hVol : FiberSystems.FiberSystemBaseChangeAndVolume.{u} k p) (hVCF : FiberSystems.VirtualCoordinatesIsFiberSystem.{u} k p) (hU : FiberSystems.IsometryExtends.{u}) (hSep : ArtinSchreierFlows.IntermediateFieldHasRelativePBasis.{u} k p)
    (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (hsm : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range ι)) (ht : IsSeparatingBasis k t) (L : FieldTower S₀ hj w₀ E) :
    ∃ (tayj : L.KKj →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n E.Q) (S : TangentModelData p L.η t j),
      (∀ x, constantCoeff (tayj x) = x) ∧ (∀ m, tayj (L.εj m) = C (L.εj m : E.Q) + X m) ∧
      (∀ x I, ‖coeff I (tayj x)‖ ≤ ‖x‖) ∧
      (∀ (f g : L.O) I, (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = hasseDeriv I f → coeff I (tayj ⟨L.ξ f, L.O_le f⟩) = L.ξ g) ∧
      S.M = S₀.M ∧
      (∀ (h : S₀.M) (h' : S.M) I (f : L.O), (h' : K) = h → (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = hasseDeriv I (S₀.Φ h) →
        coeff I (S.Φ h') = L.ξ f) ∧
      (∀ (h : S.M) (hh : L.η h ∈ L.KKj), S.Φ h = tayj ⟨L.η h, hh⟩) ∧
      ∃ y : Fin n → S.M, FiberSystems.IsRelativePBasis (⊥ : IntermediateField k S.M) y ∧
        FiberSystems.IsFiberSystem (⊥ : IntermediateField k S.M) y (L.η.comp S.M.val) S.Φ := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : CharP L.KKj p := charP_subfield L.KKj
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : CharP E.Q p := charP_of_injective_algebraMap (algebraMap k E.Q).injective p
  obtain ⟨g, hgi, hg⟩ := exists_isIsometric_algEquiv_pointEmbedding hU hp0 L
  obtain ⟨-, y, hy, -⟩ := hSep K n j S₀.a t S₀.M S₀.base_mem ht S₀.pow_mem
  let yM : Fin n → S₀.M :=
    Sum.elim (fun m : Desingularization.NonarchimedeanAnalysis.FinBelow n j => (⟨t m.1, S₀.base_mem m⟩ : S₀.M)) y ∘ ArtinSchreierFlows.BaseChangeConjugation.baseSumVerticalEquiv hj
  have hRM : FiberSystems.IsRelativePBasis (⊥ : IntermediateField k S₀.M) yM := ArtinSchreierFlows.BaseChangeConjugation.isRelativePBasis_comp_equiv hy _
  have hF0 : FiberSystems.IsFiberSystem (⊥ : IntermediateField k S₀.M) yM (ι.comp S₀.M.val) S₀.Φ :=
    (hVCF S₀.M P n _ S₀.Φ S₀.vc (Desingularization.LogResolution.FrameConstructions.ResidueFieldCardComp.cardLtResidueField_range_comp ι S₀.M.val hsm)).1 yM (ArtinSchreierFlows.BaseChangeConjugation.isSeparatingBasis_of_isRelativePBasis_bot hRM)
  have hΨ : ∀ h, S₀.Φ h ∈ L.O := fun h => (L.O_eq _).2 ⟨_, S₀.vc.contr h⟩
  have hX : ∀ l, (X l : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) ∈ L.O := fun l => (L.O_eq _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X l)
  let ψ : L.O →+* L.KKj := L.ξ.codRestrict L.KKj L.O_le
  have hψ : ∀ f, (ψ f : E.Q) = L.ξ f := fun f => rfl
  let ε : Fin n ⊕ Fin 0 → L.KKj := Sum.elim (fun l => ψ ⟨X l, hX l⟩) Fin.elim0
  have hεj : ∀ m, ε (Sum.inl m) = L.εj m := fun m => Subtype.ext (L.εj_eq m _ rfl).symm
  have hopb : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p ε := by
    have h1 := isOrthonormalPBasis_comp_equiv (sumEmptyEquiv n) L.opbKj
    have h2 : L.εj ∘ sumEmptyEquiv n = ε := by
      funext m
      rcases m with m | m
      · exact (hεj m).symm
      · exact m.elim0
    rwa [h2] at h1
  obtain ⟨T0, hT0, -⟩ := hExistsUniqueTaylorMap L.KKj (Fin n ⊕ Fin 0) ε hopb
  have hψiso : ∀ f : L.O, ‖ψ f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) := fun f => L.ξ_iso f
  have hξC : ∀ c, (L.KKj.subtype) (ψ (algebraMap P L.O c)) = E.i c := fun c => L.ξ_C c
  have hgξ : ∀ h : S₀.M, g (E.i ((ι.comp S₀.M.val) h)) = (L.KKj.subtype) (ψ ⟨S₀.Φ h, hΨ h⟩) := by
    intro h
    rw [AlgHom.comp_apply, hg, Subfield.subtype_apply, hψ, L.ξ_L h _ rfl]
    rfl
  have hsub : FiberSystems.IsIsometric (L.KKj.subtype) := fun x => rfl
  obtain ⟨-, -, hQ⟩ := hFG S₀.M P n ⊥ yM _ S₀.Φ hP hRM hF0 (Desingularization.LogResolution.FrameConstructions.ResidueFieldCardComp.cardLtResidueField_range_comp ι S₀.M.val hsm) L.O L.O_eq hΨ hX L.KKj ψ 0 Fin.elim0 T0
    hψiso hopb hT0
  obtain ⟨η₁, Φ, hη₁, hcoef, hfib⟩ := hQ E.Q L.KKj.subtype E.i g E.big hsub hgi hξC hgξ
  have hη : η₁ = L.η.comp S₀.M.val := by
    ext h
    rw [hη₁ h, Subfield.subtype_apply, hψ, L.ξ_L h _ rfl]
    rfl
  subst hη
  let tayj : L.KKj →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n E.Q :=
    (renameSumEmptyEquiv E.Q n).toRingHom.comp ((MvPowerSeries.map L.KKj.subtype).comp T0)
  have htayj : ∀ x, tayj x = renameSumEmptyEquiv E.Q n (MvPowerSeries.map L.KKj.subtype (T0 x)) := fun x => rfl
  have htc : ∀ x, constantCoeff (tayj x) = x := by
    intro x
    rw [htayj, constantCoeff_renameSumEmptyEquiv, constantCoeff_map, hT0.const]
    rfl
  have hte : ∀ m, tayj (L.εj m) = C (L.εj m : E.Q) + X m := by
    intro m
    rw [htayj, ← hεj m, hT0.gen, map_add, map_C, map_X, map_add, renameSumEmptyEquiv_C, renameSumEmptyEquiv_X_inl]
    rfl
  have htle : ∀ x I, ‖coeff I (tayj x)‖ ≤ ‖x‖ := by
    intro x I
    rw [htayj, coeff_renameSumEmptyEquiv, coeff_map]
    exact hT0.le x _
  have hψη : ∀ h : S₀.M, ψ ⟨S₀.Φ h, hΨ h⟩ = ⟨L.η h, pointEmbedding_mem_completedFirstVarsField L h⟩ := fun h =>
    Subtype.ext (by rw [hψ, L.ξ_L h _ rfl])
  have hΦ : ∀ h : S₀.M, Φ h = tayj ⟨L.η h, pointEmbedding_mem_completedFirstVarsField L h⟩ := by
    intro h
    ext I
    rw [hcoef h I, htayj, coeff_renameSumEmptyEquiv, ← hψη h]
    rfl
  have hac : ∀ (N : ℕ) (x : P), ∃ y : P, y ^ p ^ N = x := fun N x =>
    @IsAlgClosed.exists_pow_nat_eq P _ hP.ac x _ (pow_pos (Fact.out : p.Prime).pos N)
  have hTX : ∀ m, tayj ⟨L.ξ ⟨X m, (L.O_eq _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)⟩, L.O_le _⟩ =
      C (L.ξ ⟨X m, (L.O_eq _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)⟩) + X m := by
    intro m
    have e : (⟨L.ξ ⟨X m, (L.O_eq _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)⟩, L.O_le _⟩ : L.KKj) = L.εj m :=
      Subtype.ext (L.εj_eq m _ rfl).symm
    rw [e, hte]
    exact congrArg (fun x => C x + X m) (L.εj_eq m _ rfl)
  have hHasse : ∀ (h : S₀.M) I, coeff I (Φ h) =
      L.ξ ⟨hasseDeriv I (S₀.Φ h), (L.O_eq _).2 (PowerDecomposition.hasBoundedCoeffs_hasseDeriv I ((L.O_eq _).1 (hΨ h)))⟩ := by
    intro h I
    have e1 : (⟨L.η h, pointEmbedding_mem_completedFirstVarsField L h⟩ : L.KKj) = ⟨L.ξ ⟨S₀.Φ h, hΨ h⟩, L.O_le _⟩ :=
      Subtype.ext (L.ξ_L h _ rfl).symm
    rw [hΦ h, e1, PowerDecomposition.coeff_taylor_eq_hasseDeriv hac L.O L.O_eq L.ξ (E.i : P →+* E.Q) L.ξ_C L.KKj L.O_le
      tayj htc hTX ⟨S₀.Φ h, hΨ h⟩ I]
  let φ : P →ₐ[k] E.Q := g.toAlgHom.comp E.i
  have hφη : φ.comp (ι.comp S₀.M.val) = L.η.comp S₀.M.val := by
    ext h
    show g (E.i (ι h)) = L.η h
    exact hg h
  have hvc' : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p (φ.comp (ι.comp S₀.M.val)) ((seriesMapAlgHom φ).comp S₀.Φ) :=
    isVirtualCoordinates_comp_of_norm_eq S₀.vc φ (norm_isometric_comp_embedding g hgi)
  rw [hφη] at hvc'
  have hvc : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p (L.η.comp S₀.M.val) Φ := (hVol S₀.M E.Q n ⊥ yM _ Φ E.big hRM hfib
    (Desingularization.LogResolution.FrameConstructions.ResidueFieldCardComp.cardLtResidueField_range_comp L.η S₀.M.val (Desingularization.LogResolution.FrameConstructions.ResidueFieldCardComp.cardLtResidueField_range_pointEmbedding L))).2.2.2 rfl _ hvc'
  have hbase : ∀ m : Desingularization.NonarchimedeanAnalysis.FinBelow n j, Desingularization.NonarchimedeanAnalysis.VarsSubset {m' : Fin n | (m' : ℕ) < j} (Φ ⟨t m.1, S₀.base_mem m⟩) := by
    intro m I hI m' hm'
    by_contra hc
    apply hI
    rw [hHasse]
    have h0 : hasseDeriv I (S₀.Φ ⟨t m.1, S₀.base_mem m⟩) = 0 :=
      hasseDeriv_eq_zero_of_varsSubset (S₀.base m) I m' hm' hc
    have e : (⟨hasseDeriv I (S₀.Φ ⟨t m.1, S₀.base_mem m⟩), (L.O_eq _).2 (PowerDecomposition.hasBoundedCoeffs_hasseDeriv I
        ((L.O_eq _).1 (hΨ _)))⟩ : L.O) = 0 := Subtype.ext h0
    rw [e, map_zero]
  let S : TangentModelData p L.η t j :=
    { M := S₀.M, a := S₀.a, pow_mem := S₀.pow_mem, base_mem := S₀.base_mem, Φ := Φ, vc := hvc,
      base := hbase }
  have hgen : ∀ (f g : L.O) I, (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = hasseDeriv I f → coeff I (tayj ⟨L.ξ f, L.O_le f⟩) = L.ξ g := by
    intro f g I hg
    rw [PowerDecomposition.coeff_taylor_eq_hasseDeriv hac L.O L.O_eq L.ξ (E.i : P →+* E.Q) L.ξ_C L.KKj L.O_le
      tayj htc hTX f I]
    congr 1
    exact Subtype.ext hg.symm
  refine ⟨tayj, S, htc, hte, htle, hgen, rfl, fun h h' I f hh hf => ?_, fun h hh => ?_, yM, hRM, hfib⟩
  · have e : h' = h := Subtype.ext hh
    subst e
    show coeff I (Φ h') = L.ξ f
    rw [hHasse]
    congr 1
    exact Subtype.ext hf.symm
  · show Φ h = _
    rw [hΦ h]
end

end Desingularization.LogResolution.DeckTransformations.TaylorCoordinates
