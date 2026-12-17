import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.BoxTranslates
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.OffFaceMonomialSums
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.MinimalPrimeCoefficients
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.TaylorCoeffsInSpan
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.PBasisTaylorIntegralOfFrobeniusFinite
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.TaylorMapUniqueness
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.TaylorStableIdealMonomial
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisLiftUniqueness
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite

open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.LogResolution.BirationalAlgebra.LogCharts Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing

universe u

namespace TaylorWithCoeffs
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem map_val_injective (R : Subalgebra k K) {σ : Type} :
    Function.Injective (MvPowerSeries.map (σ := σ) R.val.toRingHom) := by
  intro F G h
  ext N
  have := congrArg (coeff N) h
  rw [coeff_map, coeff_map] at this
  exact this

noncomputable def taylorWithCoeffsIn (R : Subalgebra k K) {σ : Type} (τ : K →+* MvPowerSeries σ K)
    (hK : ∀ f ∈ R, CoeffsIn (R : Set K) (τ f)) (f : R) : MvPowerSeries σ R :=
  fun N => ⟨coeff N (τ f), hK f f.2 N⟩

theorem map_val_taylorWithCoeffsIn (R : Subalgebra k K) {σ : Type} (τ : K →+* MvPowerSeries σ K)
    (hK : ∀ f ∈ R, CoeffsIn (R : Set K) (τ f)) (f : R) :
    MvPowerSeries.map R.val.toRingHom (taylorWithCoeffsIn R τ hK f) = τ f := by
  ext N
  rw [coeff_map]
  rfl

noncomputable def taylorRingHom (R : Subalgebra k K) {σ : Type} (τ : K →+* MvPowerSeries σ K)
    (hK : ∀ f ∈ R, CoeffsIn (R : Set K) (τ f)) : R →+* MvPowerSeries σ R where
  toFun := taylorWithCoeffsIn R τ hK
  map_one' := map_val_injective R (by rw [map_val_taylorWithCoeffsIn, map_one, OneMemClass.coe_one, map_one])
  map_mul' f g := map_val_injective R (by rw [map_val_taylorWithCoeffsIn, map_mul, map_val_taylorWithCoeffsIn, map_val_taylorWithCoeffsIn, MulMemClass.coe_mul, map_mul])
  map_zero' := map_val_injective R (by rw [map_val_taylorWithCoeffsIn, map_zero, ZeroMemClass.coe_zero, map_zero])
  map_add' f g := map_val_injective R (by rw [map_val_taylorWithCoeffsIn, map_add, map_val_taylorWithCoeffsIn, map_val_taylorWithCoeffsIn, AddMemClass.coe_add, map_add])

theorem coe_coeff_taylorRingHom (R : Subalgebra k K) {σ : Type} (τ : K →+* MvPowerSeries σ K)
    (hK : ∀ f ∈ R, CoeffsIn (R : Set K) (τ f)) (f : R) (N : σ →₀ ℕ) :
    ((coeff N (taylorRingHom R τ hK f) : R) : K) = coeff N (τ f) := rfl

theorem laurentMonomial_add {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : laurentMonomial e (a + b) = laurentMonomial e a * laurentMonomial e b := by
  simp only [laurentMonomial, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Units.val_mul]

end TaylorWithCoeffs

open Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.TaylorWithCoeffs in
theorem faceComplementSpanIsPrime_of_taylorMapExistsUnique (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hA : LogCoordPBasisTaylorIntegral k) (hT : TaylorMapExistsUnique k) (hML : TaylorStableIdealIsMonomial k) :
    FaceComplementSpanIsPrime k := by
  intro K _ _ π R hR C Fc hFQ hface
  set S : Set K := {m | ∃ a ∈ C.Q, a ∉ Fc ∧ m = laurentMonomial C.e a} with hSdef
  have hsep : ∀ b ∈ Fc, laurentMonomial C.e b ∉ Desingularization.LogRegularModels.spanIn R S := fun b hb =>
    OffFaceMonomialSums.laurentMonomial_notMem_spanIn_offFace k hA π R hR C Fc hface hb (fun q hq => ExponentBox.exists_pow_forall_mem_of_smul_add_mem C.Q C.fg C.sat (hFQ hb) q hq)
  have h10 : laurentMonomial C.e 0 = 1 := by simp [laurentMonomial]
  refine ⟨h10 ▸ hsep 0 Fc.zero_mem, ?_⟩
  obtain ⟨τ, h0, hTay, hKR⟩ := (hT K π R hR C).1 1
  have hK : ∀ f ∈ R, CoeffsIn (R : Set K) (τ f) := hKR R.one_mem
  have hstabK : ∀ f ∈ Submodule.span R S, CoeffsIn (Desingularization.LogRegularModels.spanIn R S) (τ f) := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, haQ, haF, rfl⟩ := hx
      obtain ⟨U, hU, hτU⟩ := MonomialFormTaylor.exists_coeffsIn_map_laurentMonomial_eq_mul R τ.toRingHom C.e Sum.inl
        (fun i => by show τ _ = _; rw [hTay.1 i, map_one, one_mul]) a
      have hτU' : τ (laurentMonomial C.e a) = MvPowerSeries.C (laurentMonomial C.e a) * U := hτU
      rw [hτU', mul_comm]
      refine MonomialFormTaylor.coeffsIn_spanIn_mul hU ?_
      intro d
      rw [coeff_C]
      split_ifs
      · exact Submodule.subset_span ⟨a, haQ, haF, rfl⟩
      · exact Submodule.zero_mem _
    | zero => intro d; rw [map_zero, map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => intro d; rw [map_add, map_add]; exact Submodule.add_mem _ (hx d) (hy d)
    | smul r x _ hx =>
      rw [Subalgebra.smul_def, smul_eq_mul, map_mul]
      exact MonomialFormTaylor.coeffsIn_spanIn_mul (hK r r.2) hx
  let ψ := taylorRingHom R τ.toRingHom hK
  have hψ0 : ∀ f, constantCoeff (ψ f) = f := fun f => Subtype.ext (by
    rw [← coeff_zero_eq_constantCoeff_apply]
    show coeff 0 (τ (f : K)) = (f : K)
    rw [coeff_zero_eq_constantCoeff_apply]; exact h0 f)
  let J : Ideal R := (Submodule.span R S).comap (Algebra.linearMap R K)
  have hJ : ∀ x : R, x ∈ J ↔ (x : K) ∈ Desingularization.LogRegularModels.spanIn R S := fun x => Iff.rfl
  have hJst : ∀ f ∈ J, ∀ d, coeff d (ψ f) ∈ J := fun f hf d => (hstabK f ((hJ f).1 hf)) d
  let M : Submonoid R :=
    { carrier := {x | ∃ b ∈ Fc, (x : K) = laurentMonomial C.e b}
      mul_mem' := by
        rintro x y ⟨b, hb, hx⟩ ⟨b', hb', hy⟩
        exact ⟨b + b', Fc.add_mem hb hb', by rw [MulMemClass.coe_mul, hx, hy, laurentMonomial_add]⟩
      one_mem' := ⟨0, Fc.zero_mem, by rw [h10]; rfl⟩ }
  have hdisj : Disjoint (J : Set R) M := by
    rw [Set.disjoint_left]
    rintro x hxJ ⟨b, hb, hxb⟩
    apply hsep b hb
    rw [← hxb]; exact (hJ x).1 hxJ
  obtain ⟨𝔮, h𝔮, hJ𝔮, hd𝔮⟩ := Ideal.exists_le_prime_disjoint J M hdisj
  haveI := h𝔮
  obtain ⟨𝔭, h𝔭, h𝔭𝔮⟩ := Ideal.exists_minimalPrimes_le hJ𝔮
  have h𝔭st := MinimalPrimeCoefficients.coeff_mem_of_mem_minimalPrimes ψ hψ0 J hJst 𝔭 h𝔭
  have h𝔭p : 𝔭.IsPrime := h𝔭.1.1
  set I : Set K := (Submodule.map (Algebra.linearMap R K) (𝔭 : Submodule R R) : Set K) with hIdef
  have hImem : ∀ x : K, x ∈ I ↔ ∃ y ∈ 𝔭, (y : K) = x := fun x => by
    show x ∈ Submodule.map (Algebra.linearMap R K) (𝔭 : Submodule R R) ↔ _
    rw [Submodule.mem_map]
    exact Iff.rfl
  have hIdealSubsetRing : I ⊆ R := fun x hx => by
    obtain ⟨y, -, rfl⟩ := (hImem x).1 hx; exact y.2
  have hspan : Desingularization.LogRegularModels.spanIn R I = I := by
    show ((Submodule.span R I : Submodule R K) : Set K) = I
    rw [hIdef, Submodule.span_eq]
  have hIst : ∀ f ∈ I, CoeffsIn I (τ f) := by
    intro f hf d
    obtain ⟨y, hy, rfl⟩ := (hImem f).1 hf
    exact (hImem _).2 ⟨_, h𝔭st y hy d, rfl⟩
  have hmain := hML K π R hR C τ I h0 hTay hIdealSubsetRing hspan hIst
  have hSI : Desingularization.LogRegularModels.spanIn R S = I := by
    apply Set.Subset.antisymm
    · have hle : Submodule.span R S ≤ Submodule.map (Algebra.linearMap R K) (𝔭 : Submodule R R) := by
        rw [Submodule.span_le]
        rintro m ⟨a, haQ, haF, rfl⟩
        exact (hImem _).2 ⟨⟨laurentMonomial C.e a, LaurentMonomialNonUnits.laurentMonomial_mem_of_mem_monoid C haQ⟩,
          h𝔭.1.2 ((hJ _).2 (Submodule.subset_span ⟨a, haQ, haF, rfl⟩)), rfl⟩
      exact fun x hx => hle hx
    · have hsub : I ∩ {m | ∃ a ∈ C.Q, m = laurentMonomial C.e a} ⊆ S := by
        rintro m ⟨hmI, a, haQ, rfl⟩
        refine ⟨a, haQ, fun haF => ?_, rfl⟩
        obtain ⟨y, hy, hyeq⟩ := (hImem _).1 hmI
        exact Set.disjoint_left.1 hd𝔮 (h𝔭𝔮 hy) ⟨a, haF, hyeq⟩
      intro x hx
      rw [hmain] at hx
      exact Submodule.span_mono hsub hx
  intro x hx y hy hxy
  rw [hSI] at hxy ⊢
  obtain ⟨z, hz, hzeq⟩ := (hImem _).1 hxy
  have hz' : (⟨x, hx⟩ : R) * ⟨y, hy⟩ ∈ 𝔭 := by
    have : z = ⟨x, hx⟩ * ⟨y, hy⟩ := Subtype.ext hzeq
    rw [← this]; exact hz
  rcases h𝔭p.mem_or_mem hz' with h | h
  · exact Or.inl ((hImem _).2 ⟨_, h, rfl⟩)
  · exact Or.inr ((hImem _).2 ⟨_, h, rfl⟩)

theorem faceComplementSpanIsPrime (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] : FaceComplementSpanIsPrime k := by
  have h := Desingularization.LogResolution.ringExpChar_prime_and_charP_of_one_lt k Desingularization.LogResolution.FFiniteCharPos.pos
  have : Fact (ringExpChar k).Prime := ⟨h.1⟩
  have := h.2
  exact faceComplementSpanIsPrime_of_taylorMapExistsUnique k (logCoordPBasisTaylorIntegral_of_frobeniusFinite k (ringExpChar k))
    (taylorMapExistsUnique_of_existsUniqueTaylorMap k (ringExpChar k) (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.existsUniqueTaylorMap (ringExpChar k))) (taylorStableIdealIsMonomial_of_fFiniteCharPos k)

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite
