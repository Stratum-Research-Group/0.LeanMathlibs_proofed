import Foliation.AllRanks.Local.Splitting.DegreeZeroProjection
import Foliation.Curves.Local.Derivations.OrbitAveraging
import Foliation.Curves.Local.NormalModule.RelativeAlgebraicClosure

universe u

namespace Foliation.AllRanks.Local.Splitting

section

open Curves.Local.Derivations Polynomial

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

theorem neg_mem_Kh_of_mem {a : Ω} (ha : a ∈ henselizationField K) : -a ∈ henselizationField K := by
  obtain ⟨ha', ha⟩ := ha
  refine ⟨neg_mem ha', fun σ hσ => ?_⟩
  have e : (⟨-a, neg_mem ha'⟩ : algClosureInCompletion K) = -⟨a, ha'⟩ := rfl
  rw [e, _root_.map_neg, ha σ hσ]

theorem inv_mem_Kh_of_mem {a : Ω} (ha : a ∈ henselizationField K) : a⁻¹ ∈ henselizationField K := by
  obtain ⟨ha', ha⟩ := ha
  refine ⟨inv_mem ha', fun σ hσ => ?_⟩
  have e : (⟨a⁻¹, inv_mem ha'⟩ : algClosureInCompletion K) = (⟨a, ha'⟩ : algClosureInCompletion K)⁻¹ := rfl
  rw [e, map_inv₀, ha σ hσ]

theorem add_mem_Kh_of_mem {a b : Ω} (ha : a ∈ henselizationField K) (hb : b ∈ henselizationField K) : a + b ∈ henselizationField K := by
  obtain ⟨ha', ha⟩ := ha
  obtain ⟨hb', hb⟩ := hb
  refine ⟨add_mem ha' hb', fun σ hσ => ?_⟩
  have e : (⟨a + b, add_mem ha' hb'⟩ : algClosureInCompletion K) = ⟨a, ha'⟩ + ⟨b, hb'⟩ := rfl
  rw [e, _root_.map_add, ha σ hσ, hb σ hσ]

theorem mul_mem_Kh_of_mem {a b : Ω} (ha : a ∈ henselizationField K) (hb : b ∈ henselizationField K) : a * b ∈ henselizationField K := by
  obtain ⟨ha', ha⟩ := ha
  obtain ⟨hb', hb⟩ := hb
  refine ⟨mul_mem ha' hb', fun σ hσ => ?_⟩
  have e : (⟨a * b, mul_mem ha' hb'⟩ : algClosureInCompletion K) = ⟨a, ha'⟩ * ⟨b, hb'⟩ := rfl
  rw [e, _root_.map_mul, ha σ hσ, hb σ hσ]

theorem mem_Kh_of_mem_base {a : Ω} (ha : a ∈ K) : a ∈ henselizationField K :=
  ⟨K_le_Ka K ha, fun σ hσ => decompositionGroup_apply_of_mem hσ ha⟩

variable (K) in

def henselizationSubfield : Subfield Ω where
  carrier := henselizationField K
  mul_mem' := mul_mem_Kh_of_mem
  one_mem' := mem_Kh_of_mem_base (one_mem K)
  add_mem' := add_mem_Kh_of_mem
  zero_mem' := mem_Kh_of_mem_base (zero_mem K)
  neg_mem' := neg_mem_Kh_of_mem
  inv_mem' _ := inv_mem_Kh_of_mem

theorem mem_henselizationSubfield {a : Ω} : a ∈ henselizationSubfield K ↔ a ∈ henselizationField K := Iff.rfl

theorem mem_Ka_of_mem_henselizationSubfield {a : Ω} (ha : a ∈ henselizationSubfield K) : a ∈ algClosureInCompletion K := ha.1

theorem isIntegral_of_monic_coeffs_mem_range {A : Type*} [CommRing A] [Algebra A Ω] {p : Polynomial Ω} (hm : p.Monic)
    (hc : ∀ n, p.coeff n ∈ Set.range (algebraMap A Ω)) {x : Ω} (hx : p.eval x = 0) : IsIntegral A x := by
  have hl : p ∈ Polynomial.lifts (algebraMap A Ω) := (Polynomial.lifts_iff_coeff_lifts p).2 hc
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hm
  exact ⟨q, hqm, by rw [Polynomial.eval₂_eq_eval_map, hq, hx]⟩

theorem isIntegral_henselizationSubfield_of_mem_Ka {x : Ω} (hx : x ∈ algClosureInCompletion K) : IsIntegral (henselizationSubfield K) x := by
  have halg : IsAlgebraic K x := (Curves.Local.NormalModule.mem_relAlgClosure_iff K x).1 hx
  have hint : IsIntegral K x := halg.isIntegral
  refine isIntegral_of_monic_coeffs_mem_range (p := (minpoly K x).map (algebraMap K Ω)) ((minpoly.monic hint).map _)
    (fun n => ?_) ?_
  · rw [Polynomial.coeff_map]
    exact ⟨⟨_, mem_Kh_of_mem_base ((minpoly K x).coeff n).2⟩, rfl⟩
  · rw [Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]

theorem mem_Ka_of_isIntegral_henselizationSubfield {x : Ω} (hx : IsIntegral (henselizationSubfield K) x) : x ∈ algClosureInCompletion K := by
  apply Curves.Local.NormalModule.relAlgClosure_closed K x
  have : IsIntegral (algClosureInCompletion K) x := by
    refine isIntegral_of_monic_coeffs_mem_range (p := (minpoly (henselizationSubfield K) x).map (algebraMap (henselizationSubfield K) Ω))
      ((minpoly.monic hx).map _) (fun n => ?_) ?_
    · rw [Polynomial.coeff_map]
      exact ⟨⟨_, mem_Ka_of_mem_henselizationSubfield ((minpoly (henselizationSubfield K) x).coeff n).2⟩, rfl⟩
    · rw [Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]
  exact this.isAlgebraic

theorem exists_decompositionGroup_apply_eq_root_minpoly (a : algClosureInCompletion K) {β : Ω} (hβ : Polynomial.aeval β (minpoly (henselizationSubfield K) (a : Ω)) = 0) :
    ∃ g ∈ decompositionGroup K, ((g a : algClosureInCompletion K) : Ω) = β := by
  classical
  set P' : Polynomial (algClosureInCompletion K) := ∏ b ∈ decompositionGroupOrbit a, (X - C b) with hP'
  set p : Polynomial Ω := ∏ b ∈ decompositionGroupOrbit a, (X - C (b : Ω)) with hp
  have hpP : p = P'.map (algebraMap (algClosureInCompletion K) Ω) := by
    simp [hp, hP', Polynomial.map_prod]
  have hfix : ∀ n, ∀ g ∈ decompositionGroup K, g (P'.coeff n) = P'.coeff n := fun n g hg => by
    have h1 : P'.map (g : algClosureInCompletion K →+* algClosureInCompletion K) = P' := by
      rw [hP', Polynomial.map_prod]
      simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      have := Finset.prod_image (s := decompositionGroupOrbit a) (g := g) (f := fun b => (X - C b : Polynomial (algClosureInCompletion K)))
        (fun x _ y _ hxy => g.injective hxy)
      rw [decompositionGroupOrbit_image hg a] at this
      exact this.symm
    have h2 := congrArg (fun q : Polynomial (algClosureInCompletion K) => q.coeff n) h1
    simp only [Polynomial.coeff_map] at h2
    exact h2
  have hc : ∀ n, p.coeff n ∈ Set.range (algebraMap (henselizationSubfield K) Ω) := fun n => by
    rw [hpP, Polynomial.coeff_map]
    refine ⟨⟨((P'.coeff n : algClosureInCompletion K) : Ω), (P'.coeff n).2, fun g hg => ?_⟩, rfl⟩
    simpa only [Subtype.coe_eta] using hfix n g hg
  have hl : p ∈ Polynomial.lifts (algebraMap (henselizationSubfield K) Ω) := (Polynomial.lifts_iff_coeff_lifts p).2 hc
  obtain ⟨q, hq⟩ := hl
  rw [Polynomial.coe_mapRingHom] at hq
  have hqa : Polynomial.aeval (a : Ω) q = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hq, hp, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (self_mem_decompositionGroupOrbit a) (by simp)
  have hdvd := minpoly.dvd (henselizationSubfield K) (a : Ω) hqa
  obtain ⟨r, hr⟩ := hdvd
  have hqb : Polynomial.aeval β q = 0 := by rw [hr, _root_.map_mul, hβ, zero_mul]
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hq, hp, Polynomial.eval_prod] at hqb
  obtain ⟨b, hb, hb0⟩ := Finset.prod_eq_zero_iff.1 hqb
  obtain ⟨g, hg, rfl⟩ := mem_decompositionGroupOrbit.1 hb
  refine ⟨g, hg, ?_⟩
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hb0
  exact (sub_eq_zero.1 hb0).symm

theorem isHenselianInside_henselizationSubfield : IndEtale.IsHenselianInside (henselizationSubfield K) := by
  intro L hL σ x
  have hxint : IsIntegral (henselizationSubfield K) (x : Ω) := (Algebra.IsIntegral.isIntegral x).map L.val
  have hxKa := mem_Ka_of_isIntegral_henselizationSubfield hxint
  have hroot : Polynomial.aeval (σ x) (minpoly (henselizationSubfield K) ((⟨(x : Ω), hxKa⟩ : algClosureInCompletion K) : Ω)) = 0 := by
    show Polynomial.aeval (σ x) (minpoly (henselizationSubfield K) (L.val x)) = 0
    rw [minpoly.algHom_eq L.val L.val.injective, Polynomial.aeval_algHom_apply, minpoly.aeval, _root_.map_zero]
  obtain ⟨g, hg, hgx⟩ := exists_decompositionGroup_apply_eq_root_minpoly ⟨(x : Ω), hxKa⟩ hroot
  rw [← hgx, norm_decompositionGroup_apply hg]

def inclFiniteExt (K' : IntermediateField (henselizationSubfield K) Ω) [FiniteDimensional (henselizationSubfield K) K'] (y : K') : algClosureInCompletion K :=
  ⟨(y : Ω), mem_Ka_of_isIntegral_henselizationSubfield ((Algebra.IsIntegral.isIntegral y).map K'.val)⟩

noncomputable def restrictToFiniteExt (K' : IntermediateField (henselizationSubfield K) Ω) [FiniteDimensional (henselizationSubfield K) K']
    (g : algClosureInCompletion K ≃ₐ[k] algClosureInCompletion K) (hg : g ∈ decompositionGroup K) : K' →ₐ[henselizationSubfield K] Ω where
  toFun y := ((g (inclFiniteExt K' y) : algClosureInCompletion K) : Ω)
  map_one' := by
    rw [show inclFiniteExt K' 1 = 1 from Subtype.ext rfl, _root_.map_one]; rfl
  map_mul' y z := by
    rw [show inclFiniteExt K' (y * z) = inclFiniteExt K' y * inclFiniteExt K' z from Subtype.ext rfl, _root_.map_mul]; rfl
  map_zero' := by
    rw [show inclFiniteExt K' 0 = 0 from Subtype.ext rfl, _root_.map_zero]; rfl
  map_add' y z := by
    rw [show inclFiniteExt K' (y + z) = inclFiniteExt K' y + inclFiniteExt K' z from Subtype.ext rfl, _root_.map_add]; rfl
  commutes' e := by
    obtain ⟨he', he⟩ := e.2
    rw [show inclFiniteExt K' (algebraMap (henselizationSubfield K) K' e) = ⟨(e : Ω), he'⟩ from Subtype.ext rfl, he g hg]
    rfl

theorem restrictToFiniteExt_apply (K' : IntermediateField (henselizationSubfield K) Ω) [FiniteDimensional (henselizationSubfield K) K']
    (g : algClosureInCompletion K ≃ₐ[k] algClosureInCompletion K) (hg : g ∈ decompositionGroup K) (y : K') :
    restrictToFiniteExt K' g hg y = ((g (inclFiniteExt K' y) : algClosureInCompletion K) : Ω) := rfl

theorem exists_decompositionGroup_restrictToFiniteExt_eq [CharZero Ω] (K' : IntermediateField (henselizationSubfield K) Ω)
    [FiniteDimensional (henselizationSubfield K) K'] (τ : K' →ₐ[henselizationSubfield K] Ω) :
    ∃ g ∈ decompositionGroup K, ∃ hg : g ∈ decompositionGroup K, restrictToFiniteExt K' g hg = τ := by
  have : CharZero (henselizationSubfield K) := RingHom.charZero (algebraMap (henselizationSubfield K) Ω)
  obtain ⟨α, hα⟩ := Field.exists_primitive_element (henselizationSubfield K) K'
  have hαint : IsIntegral (henselizationSubfield K) ((α : K') : Ω) := (Algebra.IsIntegral.isIntegral α).map K'.val
  have hαKa := mem_Ka_of_isIntegral_henselizationSubfield hαint
  have hroot : Polynomial.aeval (τ α) (minpoly (henselizationSubfield K) ((⟨((α : K') : Ω), hαKa⟩ : algClosureInCompletion K) : Ω)) = 0 := by
    show Polynomial.aeval (τ α) (minpoly (henselizationSubfield K) (K'.val α)) = 0
    rw [minpoly.algHom_eq K'.val K'.val.injective, Polynomial.aeval_algHom_apply, minpoly.aeval, _root_.map_zero]
  obtain ⟨g, hg, hgα⟩ := exists_decompositionGroup_apply_eq_root_minpoly ⟨((α : K') : Ω), hαKa⟩ hroot
  refine ⟨g, hg, hg, ?_⟩
  have htop : Algebra.adjoin (henselizationSubfield K) {α} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsIntegral.isIntegral α).isAlgebraic, hα, IntermediateField.top_toSubalgebra]
  refine AlgHom.ext_of_adjoin_eq_top htop fun x hx => ?_
  rw [Set.mem_singleton_iff.1 hx]
  exact hgα

end

end Foliation.AllRanks.Local.Splitting
