import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.InvariantSubfield
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.TaylorExpansionAtLevel
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.SeparableBasis
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.InvariantSubfields
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : ChartPredatum p ι t j} {hj : j ≤ n}
  {w₀ : Fin j → series j P} {E : FieldExtensionData k P}

lemma mem_invariantSubfield_of_level (L : FieldTower S₀ hj w₀ E) (h : S₀.M) : L.η h ∈ L.KKj := by
  have := L.O_le ⟨S₀.Φ h, (L.O_eq _).2 ⟨_, S₀.vc.contr h⟩⟩
  rwa [L.ξ_L h _ rfl] at this

lemma hasseDeriv_eq_zero_of_vars_subset {σ : Type} [Fintype σ] {R : Type u} [NormedField R] {S : Set σ}
    {f : MvPowerSeries σ R} (hf : SupportedIn S f) (I : σ →₀ ℕ) (m : σ) (hm : m ∈ I.support) (hmS : m ∉ S) :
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

theorem level_maximalIdeal [Fact p.Prime] [CharP k p] (hTaylorExpansion : HullDynamics.taylorExpansion.{u} p) (hGenericFiber : HullDynamics.genericFiber.{u} k p)
    (hVol : HullDynamics.fiberVolume.{u} k p) (hValuationCompatibleFiber : HullDynamics.valuationCompatibleFiber.{u} k p) (hU : HullDynamics.universalExtension.{u}) (hSep : UniversalSplitting.SeparableIntermediate.{u} k p)
    (hP : LargeAction k P) (ht : IsSeparatingBasis k t) (hEssFiniteType : Algebra.EssFiniteType k K) (L : FieldTower S₀ hj w₀ E) :
    ∃ (tayj : L.KKj →+* series n E.Q) (S : ChartPredatum p L.η t j),
      (∀ x, constantCoeff (tayj x) = x) ∧ (∀ m, tayj (L.εj m) = C (L.εj m : E.Q) + X m) ∧
      (∀ x I, ‖coeff I (tayj x)‖ ≤ ‖x‖) ∧
      (∀ (f g : L.O) I, (g : series n P) = hasseDeriv I f → coeff I (tayj ⟨L.ξ f, L.O_le f⟩) = L.ξ g) ∧
      S.M = S₀.M ∧
      (∀ (h : S₀.M) (h' : S.M) I (f : L.O), (h' : K) = h → (f : series n P) = hasseDeriv I (S₀.Φ h) →
        coeff I (S.Φ h') = L.ξ f) ∧
      (∀ (h : S.M) (hh : L.η h ∈ L.KKj), S.Φ h = tayj ⟨L.η h, hh⟩) ∧
      ∃ y : Fin n → S.M, HullDynamics.IsRelativelySeparating (⊥ : IntermediateField k S.M) y ∧
        HullDynamics.IsFibration (⊥ : IntermediateField k S.M) y (L.η.comp S.M.val) S.Φ := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : CharP L.KKj p := charP_subring L.KKj
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : CharP E.Q p := charP_of_injective_algebraMap (algebraMap k E.Q).injective p
  obtain ⟨g, hgi, hg⟩ := residueFields_conj hU hp0 L
  obtain ⟨-, y, hy, -⟩ := hSep K n j S₀.a t S₀.M S₀.base_mem ht hEssFiniteType S₀.pow_mem
  let yM : Fin n → S₀.M :=
    Sum.elim (fun m : basisSet n j => (⟨t m.1, S₀.base_mem m⟩ : S₀.M)) y ∘ UniversalSplitting.JacobianInverse.splitEquiv hj
  have hRM : HullDynamics.IsRelativelySeparating (⊥ : IntermediateField k S₀.M) yM := UniversalSplitting.JacobianInverse.isSeparable_comp hy _
  have hF0 : HullDynamics.IsFibration (⊥ : IntermediateField k S₀.M) yM (ι.comp S₀.M.val) S₀.Φ :=
    (hValuationCompatibleFiber S₀.M P n _ S₀.Φ S₀.vc).1 yM (UniversalSplitting.JacobianInverse.isSeparableBasis_of_isSeparable hRM)
  have hΨ : ∀ h, S₀.Φ h ∈ L.O := fun h => (L.O_eq _).2 ⟨_, S₀.vc.contr h⟩
  have hX : ∀ l, (X l : series n P) ∈ L.O := fun l => (L.O_eq _).2 (SeriesComposition.hasBoundedCoeffs_X l)
  let ψ : L.O →+* L.KKj := L.ξ.codRestrict L.KKj L.O_le
  have hψ : ∀ f, (ψ f : E.Q) = L.ξ f := fun f => rfl
  let ε : Fin n ⊕ Fin 0 → L.KKj := Sum.elim (fun l => ψ ⟨X l, hX l⟩) Fin.elim0
  have hεj : ∀ m, ε (Sum.inl m) = L.εj m := fun m => Subtype.ext (L.εj_eq m _ rfl).symm
  have hopb : IsOrthogonalBasis p ε := by
    have h1 := isOrthogonalBasis_comp (towerLayerRingEquiv n) L.opbKj
    have h2 : L.εj ∘ towerLayerRingEquiv n = ε := by
      funext m
      rcases m with m | m
      · exact (hεj m).symm
      · exact m.elim0
    rwa [h2] at h1
  obtain ⟨T0, hT0, -⟩ := hTaylorExpansion L.KKj (Fin n ⊕ Fin 0) ε hopb
  have hψiso : ∀ f : L.O, ‖ψ f‖ = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (f : series n P) := fun f => L.ξ_iso f
  have hξC : ∀ c, (L.KKj.subtype) (ψ (algebraMap P L.O c)) = E.i c := fun c => L.ξ_C c
  have hgξ : ∀ h : S₀.M, g (E.i ((ι.comp S₀.M.val) h)) = (L.KKj.subtype) (ψ ⟨S₀.Φ h, hΨ h⟩) := by
    intro h
    rw [AlgHom.comp_apply, hg, Subfield.subtype_apply, hψ, L.ξ_L h _ rfl]
    rfl
  have hsub : HullDynamics.iso (L.KKj.subtype) := fun x => rfl
  obtain ⟨-, -, hQ⟩ := hGenericFiber S₀.M P n ⊥ yM _ S₀.Φ hP hRM hF0 L.O L.O_eq hΨ hX L.KKj ψ 0 Fin.elim0 T0
    hψiso hopb hT0
  obtain ⟨η₁, Φ, hη₁, hcoef, hfib⟩ := hQ E.Q L.KKj.subtype E.i g E.big hsub hgi hξC hgξ
  have hη : η₁ = L.η.comp S₀.M.val := by
    ext h
    rw [hη₁ h, Subfield.subtype_apply, hψ, L.ξ_L h _ rfl]
    rfl
  subst hη
  let tayj : L.KKj →+* series n E.Q :=
    (TowerLayerRing E.Q n).toRingHom.comp ((MvPowerSeries.map L.KKj.subtype).comp T0)
  have htayj : ∀ x, tayj x = TowerLayerRing E.Q n (MvPowerSeries.map L.KKj.subtype (T0 x)) := fun x => rfl
  have htc : ∀ x, constantCoeff (tayj x) = x := by
    intro x
    rw [htayj, constantCoeff_rescale, constantCoeff_map, hT0.const]
    rfl
  have hte : ∀ m, tayj (L.εj m) = C (L.εj m : E.Q) + X m := by
    intro m
    rw [htayj, ← hεj m, hT0.gen, map_add, map_C, map_X, map_add, rescale_C, rescale_X]
    rfl
  have htle : ∀ x I, ‖coeff I (tayj x)‖ ≤ ‖x‖ := by
    intro x I
    rw [htayj, coeff_rescale, coeff_map]
    exact hT0.le x _
  have hψη : ∀ h : S₀.M, ψ ⟨S₀.Φ h, hΨ h⟩ = ⟨L.η h, mem_invariantSubfield_of_level L h⟩ := fun h =>
    Subtype.ext (by rw [hψ, L.ξ_L h _ rfl])
  have hΦ : ∀ h : S₀.M, Φ h = tayj ⟨L.η h, mem_invariantSubfield_of_level L h⟩ := by
    intro h
    ext I
    rw [hcoef h I, htayj, coeff_rescale, ← hψη h]
    rfl
  have hac : ∀ (N : ℕ) (x : P), ∃ y : P, y ^ p ^ N = x := fun N x =>
    @IsAlgClosed.exists_pow_nat_eq P _ hP.ac x _ (pow_pos (Fact.out : p.Prime).pos N)
  have hTX : ∀ m, tayj ⟨L.ξ ⟨X m, (L.O_eq _).2 (SeriesComposition.hasBoundedCoeffs_X m)⟩, L.O_le _⟩ =
      C (L.ξ ⟨X m, (L.O_eq _).2 (SeriesComposition.hasBoundedCoeffs_X m)⟩) + X m := by
    intro m
    have e : (⟨L.ξ ⟨X m, (L.O_eq _).2 (SeriesComposition.hasBoundedCoeffs_X m)⟩, L.O_le _⟩ : L.KKj) = L.εj m :=
      Subtype.ext (L.εj_eq m _ rfl).symm
    rw [e, hte]
    exact congrArg (fun x => C x + X m) (L.εj_eq m _ rfl)
  have hHasse : ∀ (h : S₀.M) I, coeff I (Φ h) =
      L.ξ ⟨hasseDeriv I (S₀.Φ h), (L.O_eq _).2 (LayerAction.hasBoundedCoeffs_hasseDeriv I ((L.O_eq _).1 (hΨ h)))⟩ := by
    intro h I
    have e1 : (⟨L.η h, mem_invariantSubfield_of_level L h⟩ : L.KKj) = ⟨L.ξ ⟨S₀.Φ h, hΨ h⟩, L.O_le _⟩ :=
      Subtype.ext (L.ξ_L h _ rfl).symm
    rw [hΦ h, e1, LayerAction.taylor_coeff_hasseDeriv hac L.O L.O_eq L.ξ (E.i : P →+* E.Q) L.ξ_C L.KKj L.O_le
      tayj htc hTX ⟨S₀.Φ h, hΨ h⟩ I]
  let φ : P →ₐ[k] E.Q := g.toAlgHom.comp E.i
  have hφη : φ.comp (ι.comp S₀.M.val) = L.η.comp S₀.M.val := by
    ext h
    show g (E.i (ι h)) = L.η h
    exact hg h
  have hvc' : IsValuationCompatible p (φ.comp (ι.comp S₀.M.val)) ((seriesMap φ).comp S₀.Φ) :=
    hasZeroConstantCoeff_map S₀.vc φ (equiv_comp g hgi)
  rw [hφη] at hvc'
  have hvc : IsValuationCompatible p (L.η.comp S₀.M.val) Φ := (hVol S₀.M E.Q n ⊥ yM _ Φ E.big hRM hfib).2.2.2 rfl _ hvc'
  have hbase : ∀ m : basisSet n j, SupportedIn {m' : Fin n | (m' : ℕ) < j} (Φ ⟨t m.1, S₀.base_mem m⟩) := by
    intro m I hI m' hm'
    by_contra hc
    apply hI
    rw [hHasse]
    have h0 : hasseDeriv I (S₀.Φ ⟨t m.1, S₀.base_mem m⟩) = 0 :=
      hasseDeriv_eq_zero_of_vars_subset (S₀.base m) I m' hm' hc
    have e : (⟨hasseDeriv I (S₀.Φ ⟨t m.1, S₀.base_mem m⟩), (L.O_eq _).2 (LayerAction.hasBoundedCoeffs_hasseDeriv I
        ((L.O_eq _).1 (hΨ _)))⟩ : L.O) = 0 := Subtype.ext h0
    rw [e, map_zero]
  let S : ChartPredatum p L.η t j :=
    { M := S₀.M, a := S₀.a, pow_mem := S₀.pow_mem, base_mem := S₀.base_mem, Φ := Φ, vc := hvc,
      base := hbase }
  have hgen : ∀ (f g : L.O) I, (g : series n P) = hasseDeriv I f → coeff I (tayj ⟨L.ξ f, L.O_le f⟩) = L.ξ g := by
    intro f g I hg
    rw [LayerAction.taylor_coeff_hasseDeriv hac L.O L.O_eq L.ξ (E.i : P →+* E.Q) L.ξ_C L.KKj L.O_le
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

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.InvariantSubfields
