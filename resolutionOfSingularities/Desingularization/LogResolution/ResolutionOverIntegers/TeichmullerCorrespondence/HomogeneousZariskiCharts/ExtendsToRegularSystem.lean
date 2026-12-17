import Mathlib.RingTheory.RegularLocalRing.Polynomial

universe u u_1 u_2

noncomputable def Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularSystemExtension.ExtendsToRegularSystem {S : Type u} [CommRing S] [IsLocalRing S] {s : ℕ}
    (x : Fin s → S) : Prop :=
  ∃ (c : ℕ) (y : Fin c → S), Ideal.span (Set.range (Fin.append x y)) = IsLocalRing.maximalIdeal S ∧
    ringKrullDim S = ((s + c : ℕ) : WithBot ℕ∞)

theorem Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularSystemExtension.range_append {α : Type u_1} {m n : ℕ} (a : Fin m → α) (b : Fin n → α) :
    Set.range (Fin.append a b) = Set.range a ∪ Set.range b := by
  ext z
  constructor
  · rintro ⟨i, rfl⟩
    induction i using Fin.addCases with
    | left j => exact Or.inl ⟨j, (Fin.append_left a b j).symm⟩
    | right j => exact Or.inr ⟨j, (Fin.append_right a b j).symm⟩
  · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨Fin.castAdd n j, Fin.append_left a b j⟩
    · exact ⟨Fin.natAdd m j, Fin.append_right a b j⟩

theorem Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularSystemExtension.ringKrullDim_le_of_span_eq_maximalIdeal {T : Type u} [CommRing T] [IsLocalRing T] [IsNoetherianRing T]
    {n : ℕ} (u : Fin n → T) (hu : Ideal.span (Set.range u) = IsLocalRing.maximalIdeal T) :
    ringKrullDim T ≤ n := by
  classical
  have h1 : (Set.range u).ncard ≤ n := by
    rw [← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image, Set.ncard_coe_finset]
    exact Finset.card_image_le.trans (by simp)
  have h2 : Submodule.spanFinrank (IsLocalRing.maximalIdeal T) ≤ n := by
    rw [← hu]
    exact (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range u)).trans h1
  exact (ringKrullDim_le_spanFinrank_maximalIdeal T).trans (by exact_mod_cast h2)

theorem Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularSystemExtension.append_comp_eq_comp_append {α : Type u_1} {β : Type u_2} {m n : ℕ} (g : α → β)
    (a : Fin m → α) (b : Fin n → α) :
    Fin.append (fun i : Fin m => g (a i)) (fun j : Fin n => g (b j)) =
      fun i : Fin (m + n) => g (Fin.append a b i) := by
  funext i
  induction i using Fin.addCases with
  | left j => simp only [Fin.append_left]
  | right j => simp only [Fin.append_right]

theorem Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularSystemExtension.extendsToRegularSystem_polynomial_localization {S : Type u} [CommRing S] [IsLocalRing S] [IsNoetherianRing S] (T : Type u)
    [CommRing T] [IsLocalRing T] [Algebra (Polynomial S) T] (p : Ideal (Polynomial S)) [p.IsPrime]
    [IsLocalization.AtPrime T p] (hp : Ideal.comap Polynomial.C p = IsLocalRing.maximalIdeal S) {s : ℕ}
    (x : Fin s → S) (hx : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularSystemExtension.ExtendsToRegularSystem x) :
    Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularSystemExtension.ExtendsToRegularSystem fun i : Fin s => algebraMap (Polynomial S) T (Polynomial.C (x i)) := by
  obtain ⟨c, y, hspan, hdim⟩ := hx
  have : IsNoetherianRing T := IsLocalization.isNoetherianRing p.primeCompl T inferInstance
  have hT : IsLocalRing.maximalIdeal T = p.map (algebraMap (Polynomial S) T) :=
    (IsLocalization.AtPrime.map_eq_maximalIdeal p T).symm
  have hdimT : ringKrullDim T = (p.height : WithBot ENat) := by
    rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, ← IsLocalization.height_under p.primeCompl,
      IsLocalization.AtPrime.under_maximalIdeal T p]
  have hdimS : ((IsLocalRing.maximalIdeal S).height : WithBot ENat) = ((s + c : Nat) : WithBot ENat) := by
    rw [IsLocalRing.maximalIdeal_height_eq_ringKrullDim, hdim]
  have hmS : ((IsLocalRing.maximalIdeal S).height : ENat) = ((s + c : Nat) : ENat) := by
    exact_mod_cast hdimS
  set q : Ideal (Polynomial S) := (IsLocalRing.maximalIdeal S).map Polynomial.C with hqdef
  have hqp : q ≤ p := by
    rw [hqdef, ← hp]
    exact Ideal.map_comap_le
  have hqh : q.height = (IsLocalRing.maximalIdeal S).height := Polynomial.height_map_C _
  have hsq : Ideal.span (Set.range fun i => algebraMap (Polynomial S) T (Polynomial.C (Fin.append x y i))) =
      q.map (algebraMap (Polynomial S) T) := by
    rw [hqdef, ← hspan, Ideal.map_map, Ideal.map_span, ← Set.range_comp]
    rfl
  by_cases hpq : p = q
  · refine ⟨c, fun j => algebraMap (Polynomial S) T (Polynomial.C (y j)), ?_, ?_⟩
    · rw [Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularSystemExtension.append_comp_eq_comp_append (fun z => algebraMap (Polynomial S) T (Polynomial.C z)) x y, hsq, hT,
        hpq]
    · rw [hdimT, hpq, hqh, hmS]
      rfl
  · have hmax : (Ideal.comap Polynomial.C p).IsMaximal := by
      rw [hp]
      exact IsLocalRing.maximalIdeal.isMaximal S
    have hne : p ≠ Ideal.map Polynomial.C (Ideal.comap Polynomial.C p) := by
      rw [hp]
      exact hpq
    obtain ⟨g, -, hg⟩ := Polynomial.exists_monic_span_sup_map_eq S p hmax hne
    rw [hp] at hg
    have hqprime : q.IsPrime := Ideal.isPrime_map_C_of_isPrime
    have hlt : q < p := lt_of_le_of_ne hqp (Ne.symm hpq)
    have hlow : q.height + 1 ≤ p.height := Ideal.height_add_one_le_of_lt_of_isPrime hlt
    have hsp : Ideal.span (Set.range (Fin.append (fun i => algebraMap (Polynomial S) T (Polynomial.C (x i)))
        (Fin.append (fun j => algebraMap (Polynomial S) T (Polynomial.C (y j)))
          (fun _ : Fin 1 => algebraMap (Polynomial S) T g)))) = IsLocalRing.maximalIdeal T := by
      rw [Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularSystemExtension.range_append, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularSystemExtension.range_append, ← Set.union_assoc,
        ← Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularSystemExtension.range_append,
        Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularSystemExtension.append_comp_eq_comp_append (fun z => algebraMap (Polynomial S) T (Polynomial.C z)) x y,
        Ideal.span_union, hsq, hT, hg, Ideal.map_sup, Ideal.map_span, Set.image_singleton, Set.range_const]
    refine ⟨c + 1, Fin.append (fun j => algebraMap (Polynomial S) T (Polynomial.C (y j)))
      (fun _ : Fin 1 => algebraMap (Polynomial S) T g), hsp, ?_⟩
    apply le_antisymm
    · exact Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularSystemExtension.ringKrullDim_le_of_span_eq_maximalIdeal _ hsp
    · rw [hdimT]
      have h3 : (((s + (c + 1) : Nat)) : ENat) ≤ p.height := by
        rw [hqh, hmS] at hlow
        simpa [Nat.cast_add, add_assoc] using hlow
      exact_mod_cast h3
