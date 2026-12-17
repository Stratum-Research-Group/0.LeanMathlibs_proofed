import Foliation.AllRanks.Global.KummerCharts.KummerChartChangeOfTrivialization

namespace Foliation.AllRanks.Global.KummerCharts
open Polynomial Statement.RationalCharts

universe u

section EtaleOff

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem kummerChart_isEtaleAt_off (K : IntermediateField k E) (A : Subalgebra k E) (piA : Ideal A) {r' t : ℕ}
    (G : Fin r' → E) (m : ℕ) (h : Fin t → E) (e : Fin t → ℕ) (hD : IsKummerDatum K A piA G m h e) :
    letI := algebraOfLE (le_kummerChart K A G m h e hD.mem_functionField);
    ∀ (Q : Ideal (kummerChart K A G m h e)) [Q.IsPrime],
      ¬ piA ≤ Q.comap (algebraMap A (kummerChart K A G m h e)) → Algebra.IsEtaleAt A Q := by
  classical
  letI iAC := algebraOfLE (le_kummerChart K A G m h e hD.mem_functionField)
  intro Q hQ hQZ
  haveI := hD.isAlgClosed_base; haveI := hD.charZero_base; haveI := hD.isAlgClosed_ambient
  haveI : IsIntegrallyClosed A := hD.isIntegrallyClosed
  have hAC : A ≤ (kummerChart K A G m h e) := le_kummerChart K A G m h e hD.mem_functionField
  let p := Q.comap (algebraMap A (kummerChart K A G m h e))
  haveI hp : p.IsPrime := Ideal.comap_isPrime _ _

  let z : Fin r' ⊕ Fin t → E := Sum.elim G h
  have hz0 : ∀ j, z j ≠ 0 := by
    rintro (i | a)
    · exact (hD.frame_mem_ne_zero i).2
    · exact (hD.equation_mem_ne_zero a).2
  have hzK : ∀ j, z j ∈ K := by
    rintro (i | a)
    · exact (hD.frame_mem_ne_zero i).1
    · exact (hD.equation_mem_ne_zero a).1
  have hzloc : ∀ j, z j ∈ localizationAt A p ∧ (z j)⁻¹ ∈ localizationAt A p := by
    have hU := hD.isUnit_localizationAt_of_not_le p hp hQZ
    rintro (i | a)
    · exact hU.1 i
    · exact hU.2 a
  choose a b hb hab using fun j => exists_eq_div_of_mem_localizationAt A p hp (hzloc j).1
  choose c d hd hcd using fun j => exists_eq_div_of_mem_localizationAt A p hp (hzloc j).2
  let f : A := ∏ j, b j * d j
  have hf : f ∉ p := by
    have : f ∈ p.primeCompl := p.primeCompl.prod_mem (fun j _ => by
      show b j * d j ∉ p
      exact fun h' => (hp.mem_or_mem h').elim (hb j) (hd j))
    exact this
  have hne : ∀ x : A, x ∉ p → x ≠ 0 := fun x hx h0 => hx (h0 ▸ p.zero_mem)
  have hf0 : f ≠ 0 := hne f hf
  have hf0E : (f : E) ≠ 0 := fun h0 => hf0 (Subtype.ext h0)

  let Af := Localization.Away f
  have hM : Submonoid.powers f ≤ nonZeroDivisors A := powers_le_nonZeroDivisors_of_noZeroDivisors hf0
  haveI : IsDomain Af := IsLocalization.isDomain_localization hM
  haveI : IsIntegrallyClosed Af := isIntegrallyClosed_of_isLocalization _ (Submonoid.powers f) hM
  have hAEinj : Function.Injective (algebraMap A E) := Subtype.val_injective
  have hfu : IsUnit (algebraMap A E f) := isUnit_iff_ne_zero.2 hf0E
  letI iAfE : Algebra Af E := (IsLocalization.Away.lift f hfu).toAlgebra
  haveI htow : IsScalarTower A Af E :=
    IsScalarTower.of_algebraMap_eq (fun x => (IsLocalization.Away.lift_eq f hfu x).symm)
  have hAfL : ∀ x : A, algebraMap Af E (algebraMap A Af x) = (x : E) :=
    fun x => (IsScalarTower.algebraMap_apply A Af E x).symm
  have hAfinj : Function.Injective (algebraMap Af E) := by
    show Function.Injective (IsLocalization.Away.lift f hfu)
    rw [IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers f)]
    intro x y
    rw [IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq,
      (IsLocalization.injective (Localization.Away f) hM).eq_iff, hAEinj.eq_iff]
  have hfU : IsUnit (algebraMap A Af f) := IsLocalization.Away.algebraMap_isUnit f
  have hbU : ∀ j, IsUnit (algebraMap A Af (b j)) := fun j =>
    isUnit_of_dvd_unit (_root_.map_dvd _ ((dvd_mul_right (b j) (d j)).trans
      (Finset.dvd_prod_of_mem (fun j => b j * d j) (Finset.mem_univ j)))) hfU
  have hdU : ∀ j, IsUnit (algebraMap A Af (d j)) := fun j =>
    isUnit_of_dvd_unit (_root_.map_dvd _ ((dvd_mul_left (d j) (b j)).trans
      (Finset.dvd_prod_of_mem (fun j => b j * d j) (Finset.mem_univ j)))) hfU
  have hinvE : ∀ (w : Afˣ), algebraMap Af E ↑w⁻¹ = (algebraMap Af E ↑w)⁻¹ := fun w => map_units_inv _ w
  let U : Fin r' ⊕ Fin t → Af := fun j => algebraMap A Af (a j) * ↑(hbU j).unit⁻¹
  let V : Fin r' ⊕ Fin t → Af := fun j => algebraMap A Af (c j) * ↑(hdU j).unit⁻¹
  have hU : ∀ j, algebraMap Af E (U j) = z j := by
    intro j
    simp only [U, _root_.map_mul, hinvE, IsUnit.unit_spec, hAfL]
    rw [hab j, div_eq_mul_inv]
  have hV : ∀ j, algebraMap Af E (V j) = (z j)⁻¹ := by
    intro j
    simp only [V, _root_.map_mul, hinvE, IsUnit.unit_spec, hAfL]
    rw [hcd j, div_eq_mul_inv]
  have hUu : ∀ j, IsUnit (U j) := fun j => isUnit_iff_exists_inv.2 ⟨V j, hAfinj (by
    rw [_root_.map_mul, hU, hV, mul_inv_cancel₀ (hz0 j), _root_.map_one])⟩

  have hrfin := kummerRoots_finite K G m h e (fun i => (hD.frame_mem_ne_zero i).1) (fun a => (hD.equation_mem_ne_zero a).1) hD.rootDegree_pos hD.equationOrder_pos
  have hunitAf : ∀ n : ℕ, 0 < n → IsUnit (n : Af) := by
    intro n hn
    have hnk : (n : k) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    have := ((isUnit_iff_ne_zero.2 hnk).map (algebraMap k A)).map (algebraMap A Af)
    simpa using this
  have hcore := etale_adjoin_roots_of_isUnit (R := Af) (L := E) hAfinj hunitAf hrfin.toFinset (by
    intro x hx
    rw [Set.Finite.mem_toFinset] at hx
    rcases hx with ⟨i, hi⟩ | ⟨a', ha'⟩
    · exact ⟨m, hD.rootDegree_pos, U (Sum.inl i), hUu _, by rw [hU]; exact hi⟩
    · exact ⟨e a', hD.equationOrder_pos a', U (Sum.inr a'), hUu _, by rw [hU]; exact ha'⟩)
  rw [Set.Finite.coe_toFinset] at hcore
  obtain ⟨hetB, hicB⟩ := hcore
  set B := Algebra.adjoin Af (kummerRoots G m h e) with hBdef

  have hAfK : ∀ x : Af, algebraMap Af E x ∈ K := by
    intro x
    obtain ⟨⟨y, s⟩, hys⟩ := IsLocalization.surj (Submonoid.powers f) x
    have h1 := congrArg (algebraMap Af E) hys
    rw [_root_.map_mul, hAfL, hAfL] at h1
    have hs0 : ((s : A) : E) ≠ 0 := by
      obtain ⟨n, hn⟩ := s.2
      rw [← hn]; push_cast; exact pow_ne_zero _ hf0E
    have : algebraMap Af E x = (y : E) / ((s : A) : E) := by
      rw [eq_div_iff hs0]; exact h1
    rw [this]
    exact div_mem (hD.mem_functionField _ y.2) (hD.mem_functionField _ (s : A).2)
  have hBF : ∀ x ∈ B, x ∈ kummerField K G m h e := by
    let FAf : Subalgebra Af E :=
      { toSubsemiring := (kummerField K G m h e).toSubalgebra.toSubsemiring
        algebraMap_mem' := fun x => mem_kummerField_of_mem K G m h e (hAfK x) }
    have hle : B ≤ FAf := by
      rw [hBdef, Algebra.adjoin_le_iff]
      intro x hx
      exact kummerRoots_subset_kummerField K G m h e hx
    exact fun x hx => hle hx
  have hAB : ∀ y : A, (y : E) ∈ B := fun y => by
    rw [← hAfL]; exact B.algebraMap_mem _
  have hCB : ∀ x ∈ (kummerChart K A G m h e), x ∈ B := by
    intro x hx
    have hxA : IsIntegral A x := hx.1
    have hxAf : IsIntegral Af x := IsIntegral.tower_top (A := Af) hxA
    have hxB : IsIntegral B x := IsIntegral.tower_top (A := B) hxAf
    refine (isIntegrallyClosed_subalgebra_iff B).1 hicB x hxB ?_
    refine mem_fracSubfield_of_mem_kummerField K G m h e B.toSubring ?_ ?_ x hx.2
    · intro w hw
      obtain ⟨a1, ha1, b1, hb1, hb10, rfl⟩ := hD.exists_eq_div w hw
      exact ⟨a1, hAB ⟨a1, ha1⟩, b1, hAB ⟨b1, hb1⟩, hb10, rfl⟩
    · intro y hy
      exact ⟨y, Algebra.subset_adjoin hy, 1, B.one_mem, one_ne_zero, (div_one y).symm⟩
  have hfinvB : (f : E)⁻¹ ∈ B := by
    have : algebraMap Af E ↑hfU.unit⁻¹ = (f : E)⁻¹ := by
      rw [hinvE, IsUnit.unit_spec, hAfL]
    rw [← this]; exact B.algebraMap_mem _

  let fC : (kummerChart K A G m h e) := algebraMap A (kummerChart K A G m h e) f
  let Cf := Localization.Away fC
  have hfCE : ((fC : (kummerChart K A G m h e)) : E) = (f : E) := rfl
  have hfC0 : fC ≠ 0 := fun h0 => hf0E (by rw [← hfCE, h0]; rfl)
  have hMC : Submonoid.powers fC ≤ nonZeroDivisors (kummerChart K A G m h e) := powers_le_nonZeroDivisors_of_noZeroDivisors hfC0
  have hfuC : IsUnit (algebraMap (kummerChart K A G m h e) E fC) := isUnit_iff_ne_zero.2 (by
    show ((fC : (kummerChart K A G m h e)) : E) ≠ 0
    rw [hfCE]; exact hf0E)
  let ψ0 : Cf →+* E := IsLocalization.Away.lift fC hfuC
  have hψ0 : ∀ x : (kummerChart K A G m h e), ψ0 (algebraMap (kummerChart K A G m h e) Cf x) = (x : E) := fun x => IsLocalization.Away.lift_eq fC hfuC x
  have hψinj : Function.Injective ψ0 := by
    show Function.Injective (IsLocalization.Away.lift fC hfuC)
    rw [IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers fC)]
    intro x y
    rw [IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq,
      (IsLocalization.injective (Localization.Away fC) hMC).eq_iff]
    exact (Subtype.val_injective.eq_iff).symm
  have hψB : ∀ y : Cf, ψ0 y ∈ B := by
    intro y
    obtain ⟨⟨x, s⟩, hxs⟩ := IsLocalization.surj (Submonoid.powers fC) y
    obtain ⟨n, hn⟩ := s.2
    have h1 := congrArg ψ0 hxs
    rw [_root_.map_mul, hψ0, hψ0, ← hn] at h1
    have hsE : ((fC ^ n : (kummerChart K A G m h e)) : E) = (f : E) ^ n := by rw [SubmonoidClass.coe_pow, hfCE]
    rw [hsE] at h1
    have : ψ0 y = (x : E) * ((f : E)⁻¹) ^ n := by
      rw [← h1, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hf0E), mul_one]
    rw [this]
    exact mul_mem (hCB x x.2) (pow_mem hfinvB n)
  have hψsurj : ∀ w ∈ B, ∃ y : Cf, ψ0 y = w := by
    intro w hw
    haveI : Algebra.IsIntegral Af B := Algebra.IsIntegral.adjoin (fun x hx => by
      rcases hx with ⟨i, hi⟩ | ⟨a', ha'⟩
      · exact isIntegral_of_pow_eq_algebraMap hD.rootDegree_pos (c := U (Sum.inl i)) (by rw [hU]; exact hi)
      · exact isIntegral_of_pow_eq_algebraMap (hD.equationOrder_pos a') (c := U (Sum.inr a')) (by rw [hU]; exact ha'))
    have hwi : IsIntegral Af w := by
      have := (Algebra.IsIntegral.isIntegral (R := Af) (⟨w, hw⟩ : B)).map (IsScalarTower.toAlgHom Af B E)
      simpa using this
    obtain ⟨⟨s, hs⟩, hsi⟩ := IsIntegral.exists_multiple_integral_of_isLocalization (Submonoid.powers f) w hwi
    obtain ⟨n, hn⟩ := hs
    rw [Submonoid.smul_def, Algebra.smul_def] at hsi
    have hsE : algebraMap A E s = (f : E) ^ n := by
      show ((s : A) : E) = (f : E) ^ n
      rw [← hn, SubmonoidClass.coe_pow]
    rw [hsE] at hsi
    have hwF := hBF w hw
    have hfF : (f : E) ^ n ∈ kummerField K G m h e := pow_mem (mem_kummerField_of_mem K G m h e (hD.mem_functionField _ f.2)) n
    have hcC : (f : E) ^ n * w ∈ (kummerChart K A G m h e) := ⟨hsi, mul_mem hfF hwF⟩
    have hfCU : IsUnit (algebraMap (kummerChart K A G m h e) Cf fC) := IsLocalization.Away.algebraMap_isUnit fC
    refine ⟨algebraMap (kummerChart K A G m h e) Cf ⟨_, hcC⟩ * (↑hfCU.unit⁻¹) ^ n, ?_⟩
    rw [_root_.map_mul, _root_.map_pow, hψ0, map_units_inv, IsUnit.unit_spec, hψ0]
    show (f : E) ^ n * w * (((fC : (kummerChart K A G m h e)) : E)⁻¹) ^ n = w
    rw [hfCE]
    rw [inv_pow]; field_simp

  letI iAB : Algebra A B := ((algebraMap Af B).comp (algebraMap A Af)).toAlgebra
  haveI : IsScalarTower A Af B := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.FormallyEtale A Af := Algebra.FormallyEtale.of_isLocalization (Submonoid.powers f)
  haveI : Algebra.FormallyEtale A B := Algebra.FormallyEtale.comp A Af B
  let ψ1 : Cf →ₐ[A] B :=
    { toFun := fun y => ⟨ψ0 y, hψB y⟩
      map_one' := Subtype.ext (_root_.map_one ψ0)
      map_mul' := fun x y => Subtype.ext (_root_.map_mul ψ0 x y)
      map_zero' := Subtype.ext (_root_.map_zero ψ0)
      map_add' := fun x y => Subtype.ext (_root_.map_add ψ0 x y)
      commutes' := fun x => by
        apply Subtype.ext
        show ψ0 (algebraMap A Cf x) = algebraMap Af E (algebraMap A Af x)
        rw [hAfL, IsScalarTower.algebraMap_apply A (kummerChart K A G m h e) Cf, hψ0]
        rfl }
  have hbij : Function.Bijective ψ1 := by
    refine ⟨fun x y hxy => hψinj (congrArg Subtype.val hxy :), fun w => ?_⟩
    obtain ⟨y, hy⟩ := hψsurj w w.2
    exact ⟨y, Subtype.ext hy⟩
  have hFE : Algebra.FormallyEtale A Cf := Algebra.FormallyEtale.of_equiv (AlgEquiv.ofBijective ψ1 hbij).symm
  have hloc := (Algebra.basicOpen_subset_etaleLocus_iff (R := A) (A := (kummerChart K A G m h e)) (f := fC)).2 hFE
  have hQmem : (⟨Q, hQ⟩ : PrimeSpectrum (kummerChart K A G m h e)) ∈ PrimeSpectrum.basicOpen fC := by
    rw [PrimeSpectrum.mem_basicOpen]
    exact hf
  exact hloc hQmem

theorem kummerChartNormalFiniteEtaleOff (K : IntermediateField k E) (A : Subalgebra k E) (piA : Ideal A) {r' t : ℕ}
    (G : Fin r' → E) (m : ℕ) (h : Fin t → E) (e : Fin t → ℕ) : KummerChartNormalFiniteEtaleOff K A piA G m h e := by
  intro hD
  exact ⟨kummerChart_isIntegrallyClosed K A G m h e, kummerChart_finite K A piA G m h e hD,
    kummerChart_fixedPoints_eq K A piA G m h e hD, kummerChart_isEtaleAt_off K A piA G m h e hD⟩

end EtaleOff

end Foliation.AllRanks.Global.KummerCharts
