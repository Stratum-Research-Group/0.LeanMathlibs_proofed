import Foliation.AllRanks.Local.LieAlgebroid.SharpResidue

universe u

namespace Foliation.AllRanks.Local.LieAlgebroid

open IsLocalRing Curves.Local.Derivations Statement.RationalCharts Slicing LieAlgebroid Polynomial

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E}

theorem pow_mem_base_of_isHomogeneousOfDegree {n ρ : ℕ} (hv : D.IsValidWithoutGoodOrDensity n ρ) {β : Fin D.numBoundary → ℤ} {z : E} (hh : IsHomogeneousOfDegree D β z) :
    z ^ D.rootOrder ∈ D.K := by
  obtain ⟨k0, hk0, rfl⟩ := hh
  rw [mul_pow]
  refine D.K.mul_mem (pow_mem hk0 _) ?_
  unfold laurentMonomial
  rw [← Finset.prod_pow]
  refine prod_mem fun i _ => ?_
  have e : (D.n i ^ β i) ^ D.rootOrder = (D.G i) ^ β i := by
    rw [← hv.isWeakKummerData.2.2.1 i, ← zpow_natCast (D.n i ^ β i), ← zpow_natCast (D.n i), ← zpow_mul, ← zpow_mul,
      mul_comm]
  rw [e]
  exact zpow_mem (mem_K_of_mem_O hv (hv.isWeakKummerData.2.1 i)) _

theorem exists_algEquiv_apply_ne_of_not_mem [CharZero k] {n ρ : ℕ} (hv : D.IsValidWithoutGoodOrDensity n ρ) {z : E} (hzK : z ∉ D.K) :
    ∃ σ : E ≃ₐ[D.K] E, σ z ≠ z := by
  have : IsAlgClosed E := hv.isAlgClosed
  have : Algebra.IsAlgebraic D.K E := hv.isAlgebraic
  have : IsAlgClosure D.K E := ⟨hv.isAlgClosed, hv.isAlgebraic⟩
  have : Normal D.K E := IsAlgClosure.normal D.K E
  have : CharZero D.K := charZero_of_injective_algebraMap (algebraMap k D.K).injective
  have hint : IsIntegral D.K z := (Algebra.IsAlgebraic.isAlgebraic (R := D.K) z).isIntegral
  set p := minpoly D.K z with hp
  have hirr : Irreducible p := minpoly.irreducible hint
  have hsep : p.Separable := hirr.separable
  have hsplit : (p.map (algebraMap D.K E)).Splits := IsAlgClosed.splits _
  have hcard := card_rootSet_eq_natDegree hsep hsplit
  have hdeg1 : p.natDegree ≠ 1 := by
    intro h1
    obtain ⟨c, hc⟩ := minpoly.natDegree_eq_one_iff.1 h1
    apply hzK
    rw [← hc]
    exact c.2
  have hdeg0 : 0 < p.natDegree := minpoly.natDegree_pos hint
  have hzr : z ∈ p.rootSet E := (mem_rootSet.2 ⟨minpoly.ne_zero hint, minpoly.aeval D.K z⟩)
  have h2 : 1 < Fintype.card (p.rootSet E) := by rw [hcard]; omega
  obtain ⟨z', hz'⟩ := Fintype.exists_ne_of_one_lt_card h2 (⟨z, hzr⟩ : p.rootSet E)
  have hz'r := (mem_rootSet.1 z'.2).2
  have hmin : p = minpoly D.K (z' : E) := minpoly.eq_of_irreducible_of_monic hirr hz'r (minpoly.monic hint)
  have := (Normal.minpoly_eq_iff_mem_orbit E (F := D.K) (x := (z' : E)) (y := z)).1 (by rw [← hmin])
  obtain ⟨σ, hσ⟩ := this
  refine ⟨σ, ?_⟩
  have hσ' : σ z = z' := hσ
  rw [hσ']
  intro h
  exact hz' (Subtype.ext h)

theorem isInMaximalIdeal_of_isHomogeneousOfDegree_gradingDegree_ne_zero [CharZero k] {n ρ : ℕ} (hv : D.IsValidWithoutGoodOrDensity n ρ) {β : Fin D.numBoundary → ℤ} {z : E}
    (hz : z ∈ D.boundaryNormalization) (hh : IsHomogeneousOfDegree D β z) (hβ : gradingDegree D β ≠ 0) : IsInMaximalIdeal D.boundaryNormalization z := by
  refine ⟨hz, fun hu => ?_⟩
  have hloc := isLocalRing_boundaryNormalization hv
  have hz0 : z ≠ 0 := hu.2.1

  have hzK : z ∉ D.K := by
    intro hK
    obtain ⟨k0, hk0, hze⟩ := hh
    have hk0ne : k0 ≠ 0 := by rintro rfl; exact hz0 (by rw [hze, zero_mul])
    have hmK : laurentMonomial D.n β ∈ D.K := by
      have : laurentMonomial D.n β = z / k0 := by rw [hze]; field_simp
      rw [this]; exact div_mem hK hk0
    apply hβ
    unfold gradingDegree
    rw [QuotientAddGroup.eq_zero_iff]
    exact AddSubgroup.subset_closure hmK
  obtain ⟨σ, hσ⟩ := exists_algEquiv_apply_ne_of_not_mem hv hzK
  have hmK := pow_mem_base_of_isHomogeneousOfDegree hv hh
  have hm0 : D.rootOrder ≠ 0 := Nat.pos_iff_ne_zero.1 hv.isWeakKummerData.1
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective

  set R := D.boundaryNormalization with hR
  have hOR : D.localRing ≤ R := fun o ho => mem_boundaryNormalization_of_mem_O hv ho
  letI : Algebra D.localRing R := (Subalgebra.inclusion hOR).toAlgebra
  have : IsScalarTower D.localRing R E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.IsIntegral D.localRing R := ⟨fun x =>
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom D.localRing R E) Subtype.val_injective).1 (Algebra.mem_inf.1 x.2).1⟩
  set S := integralClosure R E with hS
  have hRS : ∀ r : R, (r : E) ∈ S := fun r => S.algebraMap_mem r

  have hstab : ∀ τ : E ≃ₐ[D.K] E, ∀ x ∈ S, τ x ∈ S := by
    intro τ x hx
    have hxO : IsIntegral D.localRing x := isIntegral_trans (R := D.localRing) (A := R) x hx
    let τO : E →ₐ[D.localRing] E :=
      { (τ : E →+* E) with
        commutes' := fun o => by
          have hoK : (o : E) ∈ D.K := mem_K_of_mem_O hv o.2
          have := τ.commutes (⟨(o : E), hoK⟩ : D.K)
          exact this }
    have h1 : IsIntegral D.localRing (τO x) := hxO.map τO
    exact h1.tower_top

  obtain ⟨P, hPmax, hPc⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := S) (maximalIdeal R) (by
    intro x hx
    rw [RingHom.mem_ker] at hx
    have : (x : E) = 0 := congrArg Subtype.val hx
    rw [show x = 0 from Subtype.ext this]
    exact zero_mem _)
  let σS : S →+* S :=
    { toFun := fun x => ⟨σ (x : E), hstab σ x x.2⟩
      map_one' := Subtype.ext (_root_.map_one σ)
      map_mul' := fun x y => Subtype.ext (_root_.map_mul σ (x : E) (y : E))
      map_zero' := Subtype.ext (_root_.map_zero σ)
      map_add' := fun x y => Subtype.ext (_root_.map_add σ (x : E) (y : E)) }
  have hsurj : Function.Surjective σS := fun y =>
    ⟨⟨σ.symm y, hstab σ.symm y y.2⟩, Subtype.ext (σ.apply_symm_apply (y : E))⟩
  have hQmax : (P.comap σS).IsMaximal := Ideal.comap_isMaximal_of_surjective σS hsurj
  have hQc : (P.comap σS).comap (algebraMap R S) = maximalIdeal R :=
    IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_under_of_isIntegral_of_isMaximal (P.comap σS))

  obtain ⟨o, hoO, hmax⟩ := hv.isNormalized.2 ⟨z, hz⟩
  have hdP : algebraMap R S (⟨z, hz⟩ - o) ∈ P := by
    rw [← hPc] at hmax; exact hmax
  have hdQ : σS (algebraMap R S (⟨z, hz⟩ - o)) ∈ P := by
    rw [← hQc] at hmax; exact hmax
  have hσo : σ (o : E) = o := σ.commutes (⟨(o : E), mem_K_of_mem_O hv hoO⟩ : D.K)
  let zS : S := ⟨z, hRS ⟨z, hz⟩⟩
  let ziS : S := ⟨z⁻¹, hRS ⟨z⁻¹, hu.2.2⟩⟩
  let szS : S := ⟨σ z, hstab σ z (hRS ⟨z, hz⟩)⟩
  have h1 : szS - zS ∈ P := by
    have e : szS - zS = σS (algebraMap R S (⟨z, hz⟩ - o)) - algebraMap R S (⟨z, hz⟩ - o) := by
      apply Subtype.ext
      show σ z - z = σ (z - (o : E)) - (z - (o : E))
      rw [_root_.map_sub, hσo]; ring
    rw [e]; exact P.sub_mem hdQ hdP
  set ζ : S := szS * ziS with hζ
  have hζ1 : ζ - 1 ∈ P := by
    have e : ζ - 1 = (szS - zS) * ziS := by
      apply Subtype.ext
      show σ z * z⁻¹ - 1 = (σ z - z) * z⁻¹
      field_simp
    rw [e]; exact P.mul_mem_right _ h1
  have hζm : ζ ^ D.rootOrder = 1 := by
    apply Subtype.ext
    show (σ z * z⁻¹) ^ D.rootOrder = 1
    have hσm : σ (z ^ D.rootOrder) = z ^ D.rootOrder := σ.commutes (⟨z ^ D.rootOrder, hmK⟩ : D.K)
    rw [mul_pow, ← _root_.map_pow, hσm, inv_pow]
    exact mul_inv_cancel₀ (pow_ne_zero _ hz0)
  have hζne : ζ - 1 ≠ 0 := by
    intro h
    apply hσ
    have h' : σ z * z⁻¹ - 1 = 0 := congrArg Subtype.val h
    field_simp at h'
    linear_combination h'
  have hgeom : ∑ i ∈ Finset.range D.rootOrder, ζ ^ i = 0 := by
    have := geom_sum_mul ζ D.rootOrder
    rw [hζm, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right hζne
  have hsumP : ∑ i ∈ Finset.range D.rootOrder, (ζ ^ i - 1) ∈ P := by
    refine P.sum_mem fun i _ => ?_
    obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow ζ 1 i
    rw [one_pow] at hc
    rw [hc]; exact P.mul_mem_right c hζ1
  rw [Finset.sum_sub_distrib, hgeom, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, zero_sub]
    at hsumP
  have hmP : (D.rootOrder : S) ∈ P := by simpa using P.neg_mem hsumP
  have hmE : ((D.rootOrder : S) : E) = (D.rootOrder : E) := by simp
  have hmne : (D.rootOrder : E) ≠ 0 := Nat.cast_ne_zero.2 hm0
  have hinvS : ((D.rootOrder : E))⁻¹ ∈ S := by
    have : ((D.rootOrder : E))⁻¹ = algebraMap k E ((D.rootOrder : k))⁻¹ := by simp
    rw [this]; exact hRS ⟨_, R.algebraMap_mem _⟩
  have hunit : IsUnit (D.rootOrder : S) := by
    refine isUnit_iff_exists_inv.2 ⟨⟨_, hinvS⟩, Subtype.ext ?_⟩
    show ((D.rootOrder : S) : E) * (D.rootOrder : E)⁻¹ = 1
    rw [hmE]; exact mul_inv_cancel₀ hmne
  exact hPmax.ne_top (Ideal.eq_top_of_isUnit_mem P hmP hunit)

end Foliation.AllRanks.Local.LieAlgebroid
