import Foliation.AllRanks.Local.Slicing.ResidueAlgebraicRationalChart

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Curves.Local.Derivations Polynomial Slicing

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
  {D : UniformizationData k Ω E} {C : RationalChart D}

theorem epsExtended_u_mem_relAlgClosure_of_a_eq_zero (h : IsRationalChartData C) (p : Fin C.c) (hB : C.CoordinateConditionAt p) (ha : C.center p = 0) :
    C.epsExtended (C.u p : E) ∈ relAlgClosure D.residueField := by
  obtain ⟨e1, hy, -⟩ := hB
  rw [ha, sub_zero] at e1
  have hA := h.isRational.2.1
  have hu : ((C.u p : C.R) : E) ∈ C.R := (C.u p).2
  have e2 : ((C.u p : C.R) : E) * C.monomial (fun j => (C.radiusExponent p j).toNat) =
      C.y p * C.monomial (fun j => (-C.radiusExponent p j).toNat) := by
    rw [← laurentMonomial_mul_monomial_neg hA, ← mul_assoc, e1]
  have hwR : ((C.u p : C.R) : E) * C.monomial (fun j => (C.radiusExponent p j).toNat) ∈ C.R := C.R.mul_mem hu (monomial_mem C _)
  have hwK : (((C.u p : C.R) : E) * C.monomial (fun j => (C.radiusExponent p j).toNat)) ^ (D.rootOrder * C.chartRootOrder) ∈ D.K := by
    rw [e2, mul_pow]
    refine mul_mem ?_ ?_
    · rw [pow_mul]; exact pow_mem (pow_m_mem_K_of_isHomogeneous h hy) _
    · rw [mul_comm, pow_mul]; exact pow_mem (monomial_pow_mem_K h _) _
  have hwKa := epsExtended_mem_relAlgClosure_of_pow_mem_K h hwR (Nat.mul_pos h.m_pos hA.2.1) hwK
  exact epsExtended_mem_relAlgClosure_of_mul_monomial_eq h hu hwR (fun j => (C.radiusExponent p j).toNat) 0 (by rw [monomial_zero, mul_one]) hwKa

theorem laurentMonomial_mem_localizationAwayXp (hA : C.MonomialCondition) (b : Fin C.r → ℤ) : C.laurentMonomial b ∈ localizationAwayXp C := by
  refine ⟨∑ j, (-b j).toNat, ?_⟩
  have e := prodXp_pow_mul_laurentMonomial hA b (∑ j, (-b j).toNat)
    (fun j => Finset.single_le_sum (f := fun j => (-b j).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
  rw [e]
  exact monomial_mem C _

theorem epsExtended_sum_of_mem {ι : Type*} (s : Finset ι) (f : ι → E) (hf : ∀ i ∈ s, f i ∈ C.R) :
    C.epsExtended (∑ i ∈ s, f i) = ∑ i ∈ s, C.epsExtended (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, epsExtended_of_mem C C.R.zero_mem]
             exact _root_.map_zero C.toAmbient
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      epsExtended_add C (hf a (Finset.mem_insert_self a s)) (Subalgebra.sum_mem _ fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem epsExtended_u_mem_relAlgClosure_of_a_ne_zero (h : IsRationalChartData C) (p : Fin C.c) (hB : C.CoordinateConditionAt p) (ha : C.center p ≠ 0) :
    C.epsExtended (C.u p : E) ∈ relAlgClosure D.residueField := by
  classical
  haveI := h.isAlgClosed
  have hA := h.isRational.2.1
  obtain ⟨e1, -, hor⟩ := hB
  obtain ⟨hyK, heK, -, hirr, haP, hroots, hlc, -⟩ := hor.resolve_left ha
  set S := Algebra.adjoin k (Set.range (C.centerParam p)) with hS
  set PE : Polynomial E := (C.centerPoly p).map (algebraMap S E) with hPE
  have hPE0 : PE ≠ 0 := (Polynomial.map_ne_zero_iff Subtype.val_injective).2 hirr.ne_zero
  have hcard : PE.roots.card = PE.natDegree := splits_iff_card_roots.1 (IsAlgClosed.splits PE)
  have hfac := C_leadingCoeff_mul_prod_multiset_X_sub_C hcard

  obtain ⟨w, hw, b, hlcE⟩ := hlc
  have hwR : (w : E) ∈ C.R := w.2

  have hlcRx : PE.leadingCoeff ∈ localizationAwayXp C := by
    rw [hlcE]; exact (localizationAwayXp C).mul_mem ⟨0, by rw [pow_zero, one_mul]; exact hwR⟩ (laurentMonomial_mem_localizationAwayXp hA b)
  have hRx : ∀ i, PE.coeff i ∈ localizationAwayXp C := by
    have hl : PE ∈ Polynomial.lifts (localizationAwayXp C).val.toRingHom := by
      rw [← hfac]
      refine Subsemiring.mul_mem _ ⟨Polynomial.C ⟨_, hlcRx⟩, by simp⟩ ?_
      refine Subsemiring.multiset_prod_mem _ _ fun q hq => ?_
      obtain ⟨a', ha', rfl⟩ := Multiset.mem_map.1 hq
      have : a' ∈ localizationAwayXp C := hroots a' ha'
      exact ⟨Polynomial.X - Polynomial.C ⟨a', this⟩, by simp⟩
    intro i
    obtain ⟨c, hc⟩ := (Polynomial.lifts_iff_coeff_lifts PE).1 hl i
    rw [← hc]; exact c.2
  have hSK : S ≤ D.K.toSubalgebra := Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact heK i)
  have hK : ∀ i, PE.coeff i ∈ D.K := fun i => by
    rw [hPE, Polynomial.coeff_map]; exact hSK ((C.centerPoly p).coeff i).2

  have haroot : PE.IsRoot (C.center p) := by
    rw [Polynomial.IsRoot, hPE, Polynomial.eval_map_algebraMap]; exact haP
  have haRx : C.center p ∈ localizationAwayXp C := hroots _ ((Polynomial.mem_roots hPE0).2 haroot)

  have hyRx : C.y p ∈ localizationAwayXp C := by
    have : C.y p = ((C.u p : C.R) : E) * C.laurentMonomial (C.radiusExponent p) + C.center p := by rw [e1]; ring
    rw [this]
    exact (localizationAwayXp C).add_mem ((localizationAwayXp C).mul_mem ⟨0, by rw [pow_zero, one_mul]; exact (C.u p).2⟩
      (laurentMonomial_mem_localizationAwayXp hA _)) haRx
  set d := PE.natDegree with hd
  choose Nc hNc using hRx
  obtain ⟨Na, hNa⟩ := haRx
  obtain ⟨Ny, hNy⟩ := hyRx
  set Nb := ∑ j, (-b j).toNat with hNb
  set N := (Finset.range (d + 1)).sup Nc + Na + Ny + Nb with hN
  set M := C.chartRootOrder * N with hM
  have hNM : N ≤ M := Nat.le_mul_of_pos_left N hA.2.1
  have hcR : ∀ i ∈ Finset.range (d + 1), prodXp C ^ M * PE.coeff i ∈ C.R := fun i hi =>
    prodXp_pow_mul_mem_of_le C (le_trans (le_trans (Finset.le_sup hi) (by omega)) hNM) (hNc i)
  have hcKT : ∀ i ∈ Finset.range (d + 1), C.epsExtended (prodXp C ^ M * PE.coeff i) ∈ D.residueField := fun i hi =>
    epsExtended_prodXp_pow_mul_mem_KT h (hK i) (prodXp_pow_mul_mem_of_le C (le_trans (Finset.le_sup hi) (by omega)) (hNc i))
  have haR : prodXp C ^ M * C.center p ∈ C.R := prodXp_pow_mul_mem_of_le C (by omega) hNa
  have hyR : prodXp C ^ M * C.y p ∈ C.R := prodXp_pow_mul_mem_of_le C (by omega) hNy
  have hyKT : C.epsExtended (prodXp C ^ M * C.y p) ∈ D.residueField := epsExtended_prodXp_pow_mul_mem_KT h hyK (prodXp_pow_mul_mem_of_le C (by omega) hNy)
  have hTR := prodXp_mem C

  set α := C.epsExtended (prodXp C ^ M * C.center p) with hα
  set τ := C.epsExtended (prodXp C) with hτ
  have hsum : ∑ i ∈ Finset.range (d + 1), PE.coeff i * C.center p ^ i = 0 := by
    rw [← Polynomial.eval_eq_sum_range]; exact haroot
  have hterm : ∀ i ∈ Finset.range (d + 1), prodXp C ^ (M * (d + 1)) * (PE.coeff i * C.center p ^ i) =
      (prodXp C ^ M * PE.coeff i) * (prodXp C ^ M * C.center p) ^ i * prodXp C ^ (M * (d - i)) := by
    intro i hi
    have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have e : M * (d + 1) = M + M * i + M * (d - i) := by
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hid
      rw [ht, Nat.add_sub_cancel_left]; ring
    rw [e, pow_add, pow_add, mul_pow, ← pow_mul]
    ring
  have hQ : ∑ i ∈ Finset.range (d + 1), C.epsExtended (prodXp C ^ M * PE.coeff i) * α ^ i * τ ^ (M * (d - i)) = 0 := by
    have h0 : C.epsExtended (prodXp C ^ (M * (d + 1)) * ∑ i ∈ Finset.range (d + 1), PE.coeff i * C.center p ^ i) = 0 := by
      rw [hsum, mul_zero, epsExtended_of_mem C C.R.zero_mem]
      exact _root_.map_zero C.toAmbient
    rw [Finset.mul_sum, Finset.sum_congr rfl hterm] at h0
    have hmem : ∀ i ∈ Finset.range (d + 1),
        (prodXp C ^ M * PE.coeff i) * (prodXp C ^ M * C.center p) ^ i * prodXp C ^ (M * (d - i)) ∈ C.R := fun i hi =>
      C.R.mul_mem (C.R.mul_mem (hcR i hi) (pow_mem haR _)) (pow_mem hTR _)
    rw [epsExtended_sum_of_mem _ _ hmem] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [epsExtended_mul C (C.R.mul_mem (hcR i hi) (pow_mem haR _)) (pow_mem hTR _),
      epsExtended_mul C (hcR i hi) (pow_mem haR _), epsExtended_pow C haR, epsExtended_pow C hTR]

  set Q : Polynomial Ω := ∑ i ∈ Finset.range (d + 1),
    Polynomial.C (C.epsExtended (prodXp C ^ M * PE.coeff i) * τ ^ (M * (d - i))) * X ^ i with hQdef
  have hQcoeff : ∀ j, Q.coeff j = if j ∈ Finset.range (d + 1) then
      C.epsExtended (prodXp C ^ M * PE.coeff j) * τ ^ (M * (d - j)) else 0 := by
    intro j
    rw [hQdef, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
  have hτK : τ ∈ relAlgClosure D.residueField := epsExtended_prodXp_mem_relAlgClosure h
  have hQc : ∀ j, Q.coeff j ∈ relAlgClosure D.residueField := by
    intro j
    rw [hQcoeff]
    split_ifs with hj
    · exact mul_mem (Curves.Local.NormalModule.le_relAlgClosure_self _ (hcKT j hj)) (pow_mem hτK _)
    · exact zero_mem _
  have hlcR : prodXp C ^ M * PE.leadingCoeff = (w : E) * C.monomial (fun j => M - (-b j).toNat + (b j).toNat) := by
    rw [hlcE, mul_left_comm, prodXp_pow_mul_laurentMonomial hA b M (fun j => by
      have := Finset.single_le_sum (f := fun j => (-b j).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      omega)]
  have hQ0 : Q ≠ 0 := by
    intro hQ0
    have := hQcoeff d
    rw [hQ0, Polynomial.coeff_zero, if_pos (Finset.mem_range.mpr (Nat.lt_succ_self d)), Nat.sub_self,
      Nat.mul_zero, pow_zero, mul_one] at this
    have hne : C.epsExtended (prodXp C ^ M * PE.coeff d) ≠ 0 := by
      rw [show PE.coeff d = PE.leadingCoeff from rfl, hlcR]
      exact (mem_R_and_epsExtended_ne_zero_of_isUnitMulMonomial hA ⟨w, hw, _, rfl⟩).2
    exact hne this.symm
  have hQroot : Q.IsRoot α := by
    rw [Polynomial.IsRoot, hQdef, Polynomial.eval_finsetSum, ← hQ]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    ring
  have hαK : α ∈ relAlgClosure D.residueField := by
    have := root_mem_relAlgClosure hQ0 hQc hQroot
    rwa [Curves.Local.NormalModule.relAlgClosure_idem] at this

  have hu : ((C.u p : C.R) : E) ∈ C.R := (C.u p).2
  have hw'R : prodXp C ^ M * C.y p - prodXp C ^ M * C.center p ∈ C.R := C.R.sub_mem hyR haR
  have e3 : ((C.u p : C.R) : E) * C.monomial ((fun _ => M) + fun j => (C.radiusExponent p j).toNat) =
      (prodXp C ^ M * C.y p - prodXp C ^ M * C.center p) * C.monomial (fun j => (-C.radiusExponent p j).toNat) := by
    rw [monomial_add, ← prodXp_pow, ← laurentMonomial_mul_monomial_neg hA, ← mul_sub, ← e1]
    ring
  refine epsExtended_mem_relAlgClosure_of_mul_monomial_eq h hu hw'R _ _ e3 ?_
  rw [epsExtended_sub C hyR haR]
  exact sub_mem (Curves.Local.NormalModule.le_relAlgClosure_self _ hyKT) hαK

theorem epsExtended_u_mem_relAlgClosure (h : IsRationalChartData C) (p : Fin C.c) : C.epsExtended (C.u p : E) ∈ relAlgClosure D.residueField := by
  by_cases ha : C.center p = 0
  · exact epsExtended_u_mem_relAlgClosure_of_a_eq_zero h p (h.isRational.2.2.1 p) ha
  · exact epsExtended_u_mem_relAlgClosure_of_a_ne_zero h p (h.isRational.2.2.1 p) ha

end Foliation.AllRanks.Local.Slicing
