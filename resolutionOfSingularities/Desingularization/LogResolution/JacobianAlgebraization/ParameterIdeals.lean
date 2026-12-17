import Desingularization.LogResolution.JacobianAlgebraization.AdicCompletionLifts
open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness MvPolynomial
universe u
namespace Desingularization.LogResolution.JacobianResolution.ParameterIdealCompletion

variable {κ : Type u} [Field κ] {m N : ℕ}

noncomputable abbrev powerSeriesParameterIdeal (κ : Type u) [Field κ] (m : ℕ) : Ideal (PowerSeriesRing κ m) := Ideal.span (Set.range MvPowerSeries.X)
noncomputable abbrev coeToPowerSeries (κ : Type u) [Field κ] (m : ℕ) : MvPolynomial (Fin m) κ →+* PowerSeriesRing κ m := MvPolynomial.coeToMvPowerSeries.ringHom
noncomputable abbrev powerSeriesEquivAdicCompletion (κ : Type u) [Field κ] (m : ℕ) := (MvPowerSeries.toAdicCompletionAlgEquiv (Fin m) κ).toRingEquiv

theorem powerSeriesEquivAdicCompletion_coeToPowerSeries (r : MvPolynomial (Fin m) κ) : powerSeriesEquivAdicCompletion κ m (coeToPowerSeries κ m r) = algebraMap _ _ r := by
  simp [powerSeriesEquivAdicCompletion, coeToPowerSeries, AdicCompletion.algebraMap_apply, MvPowerSeries.toAdicCompletion_coe]

theorem map_powerSeriesParameterIdeal : (powerSeriesParameterIdeal κ m).map (powerSeriesEquivAdicCompletion κ m) = (idealOfVars (Fin m) κ).map (algebraMap _ (AdicCompletion (idealOfVars (Fin m) κ) _)) := by
  simp_rw [Ideal.map_span, ← Set.range_comp]
  congr 2; ext1 i
  have := powerSeriesEquivAdicCompletion_coeToPowerSeries (κ := κ) (X i : MvPolynomial (Fin m) κ)
  simpa [coeToPowerSeries] using this

theorem mem_powerSeriesParameterIdeal_pow_iff (n : ℕ) (f : PowerSeriesRing κ m) : f ∈ powerSeriesParameterIdeal κ m ^ n ↔
    powerSeriesEquivAdicCompletion κ m f ∈ ((idealOfVars (Fin m) κ).map (algebraMap _ (AdicCompletion (idealOfVars (Fin m) κ) _))) ^ n := by
  rw [← map_powerSeriesParameterIdeal, ← Ideal.map_pow, Ideal.apply_mem_of_equiv_iff]

theorem exists_sub_coeToPowerSeries_mem_pow (n : ℕ) (f : PowerSeriesRing κ m) : ∃ r, f - coeToPowerSeries κ m r ∈ powerSeriesParameterIdeal κ m ^ n := by
  obtain ⟨r, hr⟩ := exists_sub_algebraMap_mem_map_pow _ (idealOfVars_fg (Fin m) κ) n (powerSeriesEquivAdicCompletion κ m f)
  exact ⟨r, (mem_powerSeriesParameterIdeal_pow_iff n _).2 (by rwa [map_sub, powerSeriesEquivAdicCompletion_coeToPowerSeries])⟩

theorem mem_idealOfVars_pow_of_coeToPowerSeries_mem (n : ℕ) (r : MvPolynomial (Fin m) κ) (h : coeToPowerSeries κ m r ∈ powerSeriesParameterIdeal κ m ^ n) : r ∈ idealOfVars (Fin m) κ ^ n :=
  mem_pow_of_algebraMap_mem_map_pow _ (idealOfVars_fg (Fin m) κ) n r (by rw [← powerSeriesEquivAdicCompletion_coeToPowerSeries]; exact (mem_powerSeriesParameterIdeal_pow_iff n _).1 h)

noncomputable abbrev parameterIdeal (κ : Type u) [Field κ] (m N : ℕ) : Ideal (PolynomialRingOverPowerSeries κ m N) := Ideal.span (Set.range (parameter κ N))
noncomputable def polynomialParameter (κ : Type u) [Field κ] {m : ℕ} (N : ℕ) (i : Fin m) : PolynomialRingOverPolynomial κ m N := C (X i)
noncomputable abbrev polynomialParameterIdeal (κ : Type u) [Field κ] (m N : ℕ) : Ideal (PolynomialRingOverPolynomial κ m N) := Ideal.span (Set.range (polynomialParameter κ N))

theorem mapCoeToPowerSeries_polynomialParameter (i : Fin m) : mapCoeToPowerSeries κ m N (polynomialParameter κ N i) = parameter κ N i := by simp [mapCoeToPowerSeries, polynomialParameter, parameter]

theorem parameterIdeal_eq_map_C : parameterIdeal κ m N = (powerSeriesParameterIdeal κ m).map C := by
  rw [Ideal.map_span, ← Set.range_comp]; rfl
theorem polynomialParameterIdeal_eq_map_C : polynomialParameterIdeal κ m N = (idealOfVars (Fin m) κ).map C := by
  rw [idealOfVars, Ideal.map_span, ← Set.range_comp]; rfl

theorem exists_sub_mapCoeToPowerSeries_mem_pow (n : ℕ) (f : PolynomialRingOverPowerSeries κ m N) : ∃ r, f - mapCoeToPowerSeries κ m N r ∈ parameterIdeal κ m N ^ n := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨r, hr⟩ := exists_sub_coeToPowerSeries_mem_pow n a
    refine ⟨C r, ?_⟩
    rw [parameterIdeal_eq_map_C, ← Ideal.map_pow]
    have := Ideal.mem_map_of_mem (C : PowerSeriesRing κ m →+* PolynomialRingOverPowerSeries κ m N) hr
    simpa [mapCoeToPowerSeries] using this
  | add f g hf hg =>
    obtain ⟨r, hr⟩ := hf; obtain ⟨s, hs⟩ := hg
    exact ⟨r + s, by convert add_mem hr hs using 1; rw [map_add]; ring⟩
  | mul_X f i hf =>
    obtain ⟨r, hr⟩ := hf
    refine ⟨r * X i, ?_⟩
    convert Ideal.mul_mem_right (X i) _ hr using 1
    simp [mapCoeToPowerSeries]; ring

theorem mem_polynomialParameterIdeal_pow_of_map_mem (n : ℕ) (r : PolynomialRingOverPolynomial κ m N) (h : mapCoeToPowerSeries κ m N r ∈ parameterIdeal κ m N ^ n) : r ∈ polynomialParameterIdeal κ m N ^ n := by
  rw [parameterIdeal_eq_map_C, ← Ideal.map_pow, mem_map_C_iff] at h
  rw [polynomialParameterIdeal_eq_map_C, ← Ideal.map_pow, mem_map_C_iff]
  intro d
  exact mem_idealOfVars_pow_of_coeToPowerSeries_mem n _ (by simpa [mapCoeToPowerSeries, coeff_map] using h d)

theorem exists_ringHom_polynomialRingOverPowerSeries_extend {C' : Type u} [CommRing C'] (K : Ideal C') [IsAdicComplete K C'] (g : PolynomialRingOverPolynomial κ m N →+* C')
    (hg : ∀ i, g (polynomialParameter κ N i) ∈ K) : ∃ G : PolynomialRingOverPowerSeries κ m N →+* C', ∀ r, G (mapCoeToPowerSeries κ m N r) = g r := by
  obtain ⟨G, hG⟩ := exists_ringHom_adicCompletion_extend (idealOfVars (Fin m) κ) K (g.comp C) (by
    rw [idealOfVars, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact hg i)
  refine ⟨eval₂Hom (G.comp (powerSeriesEquivAdicCompletion κ m).toRingHom) fun j => g (X j), fun r => ?_⟩
  induction r using MvPolynomial.induction_on with
  | C a =>
    have := hG a
    rw [← powerSeriesEquivAdicCompletion_coeToPowerSeries] at this
    simpa [mapCoeToPowerSeries] using this
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add]
  | mul_X f i hf => rw [map_mul, map_mul, hf, map_mul]; simp [mapCoeToPowerSeries]

section
variable {R S : Type u} [CommRing R] [CommRing S]

theorem intDerivation_mem_pow_of_mem_pow_succ (d : IntDerivation R) (I : Ideal R) (n : ℕ) {x : R} (hx : x ∈ I ^ (n + 1)) : d.1 x ∈ I ^ n := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) fun a b ha hb => by rw [map_add]; exact add_mem ha hb
    rw [d.2]
    refine add_mem (Ideal.mul_mem_right _ _ ha) ?_
    rw [pow_succ']; exact Ideal.mul_mem_mul hb (ih ha)

variable (p : ℕ) [Fact p.Prime]

theorem derivation_mem_of_isPBasis [CharP S p] {D : ℕ} {v : Fin D → R} (hv : IsPBasis p v) (ι : R →+* S) (δ : R →+ S)
    (hδ : ∀ a b, δ (a * b) = ι a * δ b + ι b * δ a) (K : Ideal S) (hK : ∀ i, δ (v i) ∈ K) (f : R) : δ f ∈ K := by
  have h1 : δ 1 = 0 := by
    have := hδ 1 1
    simp only [mul_one, map_one, one_mul] at this
    exact left_eq_add.1 this
  have hm : ∀ a b, δ a ∈ K → δ b ∈ K → δ (a * b) ∈ K := fun a b ha hb => by
    rw [hδ]; exact add_mem (K.mul_mem_left _ hb) (K.mul_mem_left _ ha)
  have hp : ∀ a (n : ℕ), δ (a ^ (n + 1)) = ((n + 1 : ℕ) : S) * ι a ^ n * δ a := fun a n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, hδ, ih, map_pow]; push_cast; ring
  have hpp : ∀ a, δ (a ^ p) = 0 := fun a => by
    obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := (Fact.out : p.Prime).pos; omega⟩
    have := hp a q
    rw [← hq, CharP.cast_eq_zero, zero_mul, zero_mul] at this
    exact this
  obtain ⟨a, ha, -⟩ := hv f
  rw [ha, map_sum]
  refine K.sum_mem fun I _ => hm _ _ ?_ (by rw [hpp]; exact K.zero_mem)
  refine Finset.prod_induction _ (fun x => δ x ∈ K) hm (by rw [h1]; exact K.zero_mem) fun i _ => ?_
  generalize (I i : ℕ) = e
  induction e with
  | zero => rw [pow_zero, h1]; exact K.zero_mem
  | succ e ih => rw [pow_succ]; exact hm _ _ ih (hK i)

theorem exists_intDerivation_apply_eq_of_isPBasis [CharP R p] {D : ℕ} {v : Fin D → R} (hv : IsPBasis p v) (a : Fin D → R) :
    ∃ d : IntDerivation R, ∀ i, d.1 (v i) = a i := by
  have : CharP (TrivSqZeroExt R R) p := charP_of_injective_algebraMap (R := R) TrivSqZeroExt.inl_injective p
  let fs : (TrivSqZeroExt R R) →+* R := (TrivSqZeroExt.fstHom R R R).toRingHom
  have hN : RingHom.ker fs ^ 2 = ⊥ := by
    rw [pow_two, eq_bot_iff, Ideal.mul_le]
    intro x hx y hy
    have hx' : x.fst = 0 := hx
    have hy' : y.fst = 0 := hy
    rw [Ideal.mem_bot]
    ext <;> simp [hx', hy']
  obtain ⟨φ, ⟨h1, h2⟩, -⟩ := PBasisComponents.pBasisLiftUniqueOfNilpotent (p := p) R (TrivSqZeroExt R R) v hv (RingHom.ker fs) 2 hN
    ((Ideal.Quotient.mk _).comp (algebraMap R (TrivSqZeroExt R R))) (fun i => TrivSqZeroExt.inl (v i) + TrivSqZeroExt.inr (a i)) (fun i => by
      rw [RingHom.comp_apply, Ideal.Quotient.eq]
      show TrivSqZeroExt.fst _ = 0
      simp [TrivSqZeroExt.algebraMap_eq_inl])
  have hf : ∀ f, (φ f).fst = f := fun f => by
    have := Ideal.Quotient.eq.1 (RingHom.congr_fun h1 f)
    have h3 : TrivSqZeroExt.fst (φ f - algebraMap R (TrivSqZeroExt R R) f) = 0 := this
    simpa [TrivSqZeroExt.algebraMap_eq_inl, sub_eq_zero] using h3
  refine ⟨⟨{ toFun := fun f => (φ f).snd, map_zero' := by simp, map_add' := fun x y => by simp }, fun x y => ?_⟩, fun i => ?_⟩
  · show (φ (x * y)).snd = x * (φ y).snd + y * (φ x).snd
    rw [map_mul, TrivSqZeroExt.snd_mul, hf, hf]; simp [mul_comm]
  · show (φ (v i)).snd = a i
    rw [h2]; simp
end

end Desingularization.LogResolution.JacobianResolution.ParameterIdealCompletion
