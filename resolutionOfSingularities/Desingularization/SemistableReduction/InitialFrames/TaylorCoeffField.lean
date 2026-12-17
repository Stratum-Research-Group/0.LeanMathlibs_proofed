import Desingularization.PowerSeriesOrder.FormalJacobian
import Desingularization.SemistableReduction.TaylorPolydiscs.UniversalPolydiscFiber
open MvPowerSeries
open scoped Cardinal

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.TaylorCoefficientField
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

variable {p : ℕ} [hp : Fact p.Prime]

section
variable {P : Type u} [NormedField P] {j : ℕ} (K' : Subfield P)

def liftCoeffs (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hf : ∀ I, coeff I f ∈ K') : MvPowerSeries (Fin j) K' := fun I => ⟨coeff I f, hf I⟩

lemma map_subtype_liftCoeffs (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hf : ∀ I, coeff I f ∈ K') : map K'.subtype (liftCoeffs K' f hf) = f := by
  ext I
  rw [coeff_map]
  rfl

lemma eq_of_map_subtype_eq {A B : MvPowerSeries (Fin j) K'} (h : map K'.subtype A = map K'.subtype B) : A = B := by
  ext I
  have h' := congrArg (coeff I) h
  rw [coeff_map, coeff_map] at h'
  exact h'

lemma constantCoeff_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (g : MvPowerSeries (Fin j) R) :
    constantCoeff (map f g) = f (constantCoeff g) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply]

noncomputable def taylorCoeffField (tay' : K' →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (h5 : ∀ x I, coeff I (tay' x) ∈ K') : K' →+* MvPowerSeries (Fin j) K' where
  toFun x := liftCoeffs K' (tay' x) (h5 x)
  map_one' := eq_of_map_subtype_eq K' (by rw [map_subtype_liftCoeffs, map_one, map_one])
  map_mul' x y := eq_of_map_subtype_eq K' (by
    rw [map_subtype_liftCoeffs, map_mul (map K'.subtype), map_subtype_liftCoeffs, map_subtype_liftCoeffs, map_mul])
  map_zero' := eq_of_map_subtype_eq K' (by rw [map_subtype_liftCoeffs, map_zero, map_zero])
  map_add' x y := eq_of_map_subtype_eq K' (by
    rw [map_subtype_liftCoeffs, map_add (map K'.subtype), map_subtype_liftCoeffs, map_subtype_liftCoeffs, map_add])

lemma map_subtype_taylorCoeffField (tay' : K' →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (h5 : ∀ x I, coeff I (tay' x) ∈ K') (x : K') :
    map K'.subtype (taylorCoeffField K' tay' h5 x) = tay' x := map_subtype_liftCoeffs K' _ _
end

section
variable {k : Type u} [Field k] {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P]
  {j : ℕ} (K' : Subfield P) (u : Fin j → K') (tay' : K' →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)

lemma supN_taylor_eq_norm (hc : ∀ x, constantCoeff (tay' x) = x)
    (hle : ∀ x I, ‖coeff I (tay' x)‖ ≤ ‖(x : P)‖) (x : K') : Desingularization.NonarchimedeanAnalysis.supNorm (tay' x) = ‖(x : P)‖ := by
  apply le_antisymm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) (hle x))
  have h := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm ⟨‖(x : P)‖, hle x⟩ 0
  rwa [coeff_zero_eq_constantCoeff_apply, hc] at h

theorem exists_isometric_conj_taylor [CharP P p] (hBig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (hUE : UniversalPolydiscs.IsometryExtends.{u}) (hBE : UniversalPolydiscs.ExistsBigExtension k)
    (hu : Desingularization.FiniteGeneration.FormalPartialDerivatives.SpansOverPthPowers p u) (h5 : ∀ x I, coeff I (tay' x) ∈ K')
    (hc : ∀ x, constantCoeff (tay' x) = x) (hu' : ∀ m, tay' (u m) = C (u m : P) + X m)
    (hle : ∀ x I, ‖coeff I (tay' x)‖ ≤ ‖(x : P)‖) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) :
    ∃ (Q : Type u) (_ : NormedField Q) (_ : IsUltrametricDist Q) (_ : Algebra k Q)
      (ξ : G.E →+* Q) (g : Q ≃+* Q), Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k Q ∧ (∀ x, ‖ξ x‖ = ‖x‖) ∧ (∀ x, ‖g x‖ = ‖x‖) ∧
      ∀ (x : K') (hx : tay' x ∈ G.O), map ξ (G.taylor (G.ψ ⟨tay' x, hx⟩)) =
        map (g : Q →+* Q) (map ((ξ.comp G.ψ).comp (algebraMap P G.O)) (tay' x)) := by
  have hO : ∀ x, tay' x ∈ G.O := fun x => (G.O_eq _).2 ⟨_, hle x⟩
  have hpO : ((p : ℕ) : G.O) = 0 := by
    rw [← map_natCast (algebraMap P G.O) p, CharP.cast_eq_zero, map_zero]
  have : CharP G.E p :=
    (CharP.charP_iff_prime_eq_zero hp.out).2 (by rw [← map_natCast G.ψ p, hpO, map_zero])
  have hAlgC : ∀ c : P, ((algebraMap P G.O c : G.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = C c := fun c =>
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C (Fin j) P c
  let T : K' →+* G.O := tay'.codRestrict G.O hO
  let θ : K' →+* G.E := G.ψ.comp T
  let T₀ := taylorCoeffField K' tay' h5
  have hT₀c : ∀ y, constantCoeff (T₀ y) = y := fun y => Subtype.ext (by
    have h := constantCoeff_map K'.subtype (T₀ y)
    rw [map_subtype_taylorCoeffField, hc] at h
    exact h.symm)
  have hT₀u : ∀ m, T₀ (u m) = C (u m) + X m := fun m =>
    eq_of_map_subtype_eq K' (by rw [map_subtype_taylorCoeffField, hu', map_add, map_C, map_X]; rfl)
  have hac := hBig.ac
  have hperf : G.taylor.comp (G.ψ.comp (algebraMap P G.O)) = (C : G.E →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E).comp (G.ψ.comp (algebraMap P G.O)) :=
    Desingularization.FiniteGeneration.FormalPartialDerivatives.ringHom_ext_of_perfect (p := p) (fun x => IsAlgClosed.exists_pow_nat_eq x hp.out.pos) _ _
      (fun y => by simp only [RingHom.comp_apply, G.constantCoeff_taylor, constantCoeff_C])
  have hTu : ∀ m, T (u m) = algebraMap P G.O (u m) + G.u m := fun m => Subtype.ext (by
    show tay' (u m) = _
    rw [hu', Subalgebra.coe_add, hAlgC, G.u_eq])
  have hF : G.taylor.comp θ = (map θ).comp T₀ := by
    refine Desingularization.FiniteGeneration.FormalPartialDerivatives.ringHom_ext_of_spansOverPthPowers (p := p) hu _ _ (fun y => ?_) (fun m => ?_)
    · show constantCoeff (G.taylor (θ y)) = constantCoeff (map θ (T₀ y))
      rw [G.constantCoeff_taylor, constantCoeff_map, hT₀c]
    · show G.taylor (G.ψ (T (u m))) = map θ (T₀ (u m))
      have h1 := RingHom.congr_fun hperf (u m : P)
      simp only [RingHom.comp_apply] at h1
      have h2 : θ (u m) = G.ψ (algebraMap P G.O (u m)) + G.ψ (G.u m) := by
        show G.ψ (T (u m)) = _
        rw [hTu, map_add]
      rw [hT₀u, map_add, map_C, map_X, h2, hTu, map_add, map_add, G.taylor_coordinate, h1, map_add]
      abel
  letI : Algebra k G.E := (G.ψ.comp ((algebraMap P G.O).comp (algebraMap k P))).toAlgebra
  have htriv : ∀ c : k, c ≠ 0 → ‖algebraMap k G.E c‖ = 1 := fun c hc0 => by
    show ‖G.ψ (algebraMap P G.O (algebraMap k P c))‖ = 1
    rw [G.iso, hAlgC, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_C]
    exact hBig.triv c hc0
  obtain ⟨Q, _, _, _, ξ', hQ, hξ, hcard⟩ := hBE G.E htriv (max Cardinal.aleph0 (Cardinal.mk P))
  let ξ : G.E →+* Q := ξ'.toRingHom
  let ι : K' →+* Q := (ξ.comp G.ψ).comp ((algebraMap P G.O).comp K'.subtype)
  let e := ι.rangeRestrictFieldEquiv
  let σ : ι.fieldRange →+* Q := (ξ.comp θ).comp e.symm.toRingHom
  have hσ : ∀ x, σ (e x) = ξ (θ x) := by
    intro x
    show ξ (θ (e.symm (e x))) = _
    rw [e.symm_apply_apply]
  have he : ∀ x, ((e x : ι.fieldRange) : Q) = ι x := fun x => rfl
  have hιn : ∀ x : K', ‖ι x‖ = ‖(x : P)‖ := by
    intro x
    show ‖ξ' (G.ψ (algebraMap P G.O x))‖ = _
    rw [hξ, G.iso, hAlgC, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_C]
  have hθn : ∀ x : K', ‖ξ (θ x)‖ = ‖(x : P)‖ := by
    intro x
    show ‖ξ' (G.ψ (T x))‖ = _
    rw [hξ, G.iso]
    exact supN_taylor_eq_norm K' tay' hc hle x
  have hMax : UniversalPolydiscs.IsMaximalValuedField Q := ⟨hQ.ac, hQ.sph, hQ.onto⟩
  have hcardM : Cardinal.mk ι.fieldRange < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField Q) :=
    calc Cardinal.mk ι.fieldRange = Cardinal.mk K' := (Cardinal.mk_congr e.toEquiv).symm
      _ ≤ Cardinal.mk P := Cardinal.mk_subtype_le _
      _ ≤ max Cardinal.aleph0 (Cardinal.mk P) := le_max_right _ _
      _ < _ := hcard
  obtain ⟨g, hg, hgM⟩ := hUE Q hMax ι.fieldRange σ
    (fun y => by obtain ⟨x, rfl⟩ := e.surjective y; rw [hσ, he, hθn, hιn])
    (Or.inl ⟨(le_max_left _ _).trans_lt hcard, hcardM⟩)
  have hgι : ∀ x : K', g (ι x) = ξ (θ x) := fun x => by
    have h := hgM (e x)
    rw [he, hσ] at h
    exact h
  refine ⟨Q, inferInstance, inferInstance, inferInstance, ξ, g, hQ, hξ, hg, fun x hx => ?_⟩
  have h1 : G.taylor (θ x) = map θ (T₀ x) := RingHom.congr_fun hF x
  show map ξ (G.taylor (θ x)) = _
  rw [h1, ← map_subtype_taylorCoeffField K' tay' h5 x]
  ext I
  simp only [coeff_map]
  exact (hgι _).symm
end

end Desingularization.SemistableReduction.AffinoidFrames.TaylorCoefficientField
