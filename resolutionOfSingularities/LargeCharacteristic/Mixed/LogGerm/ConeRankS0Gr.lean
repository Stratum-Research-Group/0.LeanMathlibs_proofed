import LargeCharacteristic.Mixed.LogGerm.ConeRankS0Data

noncomputable section

universe u

open scoped Classical

open IsLocalRing

namespace LargeCharacteristic.Mixed

section ConeRankS0

variable {D : Type u} [CommRing D] [IsLocalRing D] {m a f : ℕ}
  {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D} {N : ℕ} {nY : Fin a → ℕ} {nE : Fin 0 → ℕ}

private theorem coneRankS0Gr_vertex_eq (x : Fin m → D) (Y : Fin a → D) (e : Fin 0 → D) (N : ℕ)
    (nY : Fin a → ℕ) (nE : Fin 0 → ℕ) :
    logVertexAlgebra x Y e N nY nE = vertexAlgebra x Y N nY := by
  unfold logVertexAlgebra vertexAlgebra
  have h0 : Set.range (fun j => Laurent.monomial (fun _ => -(nE j : ℤ)) (e j)) =
      (∅ : Set (Laurent D 1)) := Set.range_eq_empty _
  rw [h0, Set.union_empty]

private def coneRankS0Gr_var (a : ℕ) (nE : Fin 0 → ℕ) : LogConeVar a nE ≃ Fin a :=
  haveI : IsEmpty {j : Fin 0 // 0 < nE j} := ⟨fun j => Fin.elim0 j.1⟩
  Equiv.sumEmpty (Fin a) {j : Fin 0 // 0 < nE j}

theorem coneRankS0_gr_rank [IsReduced D] [IsNoetherianRing D] {e : Fin 0 → D} (hN : 0 < N)
    (hnY : ∀ j, 0 < nY j)
    (hmem : ∀ i, x i ∈ valuativeLevel (Fin.append Y e)
      (Fin.append (fun j => (nY j : ℝ)) fun j => (nE j : ℝ)) N)
    (hker : logConeKer x Y e N nY nE =
      Ideal.span (Set.range x ∪ Set.range Y ∪ {z | ∃ j, 0 < nE j ∧ z = e j}))
    [IsDomain (logConeBase x Y e N nY nE)]
    [(coneRankS0Data e nE x Y N nY hN hnY hmem).P.IsPrime] :
    (letI := (logConeMap x Y e N nY nE).toModule;
      genericRank (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE))
        (logGr x Y e N nY nE)) = (coneRankS0Data e nE x Y N nY hN hnY hmem).rank := by
  set Dd := coneRankS0Data e nE x Y N nY hN hnY hmem with hDd
  have hsub : logVertexAlgebra x Y e N nY nE = Dd.rees := coneRankS0Gr_vertex_eq x Y e N nY nE
  let φ : logVertexAlgebra x Y e N nY nE ≃ₐ[D] Dd.rees := Subalgebra.equivOfEq _ _ hsub
  have hφT : φ (logVertexT x Y e N nY nE) = vertexT Dd.x Dd.Y Dd.N Dd.n := Subtype.ext rfl
  have hφY : ∀ j, φ (logVertexY x Y e N nY nE j) = vertexY Dd.x Dd.Y Dd.N Dd.n j :=
    fun j => Subtype.ext rfl
  have hspan : Ideal.span {vertexT Dd.x Dd.Y Dd.N Dd.n} =
      (Ideal.span {logVertexT x Y e N nY nE}).map (φ.toRingEquiv : _ →+* Dd.rees) := by
    rw [Ideal.map_span, Set.image_singleton]
    congr 2
  let ψ : logGr x Y e N nY nE ≃+* Dd.gr :=
    Ideal.quotientEquiv _ _ φ.toRingEquiv hspan
  have hP : RingHom.ker (algebraMap D (logGr x Y e N nY nE)) = Dd.P :=
    (coneRankS0_P hN hnY hmem hker).symm
  let α : logConeBase x Y e N nY nE ≃+* Dd.A := Ideal.quotEquivOfEq hP
  let Φ : MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE) ≃+* Dd.polyRing :=
    (MvPolynomial.renameEquiv _ (coneRankS0Gr_var a nE)).toRingEquiv.trans
      (MvPolynomial.mapEquiv (Fin a) α)
  have hΦ : ∀ p, Φ p = MvPolynomial.map (α : logConeBase x Y e N nY nE →+* Dd.A)
      (MvPolynomial.rename (coneRankS0Gr_var a nE) p) := fun p => rfl
  have hcomp : ∀ p, ψ (logConeMap x Y e N nY nE p) = Dd.grMap (Φ p) := by
    suffices h : (ψ : logGr x Y e N nY nE →+* Dd.gr).comp (logConeMap x Y e N nY nE) =
        Dd.grMap.comp (Φ : _ →+* Dd.polyRing) by
      intro p
      exact congrArg (fun g => g p) h
    apply MvPolynomial.ringHom_ext
    · intro c
      obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective c
      rw [RingHom.comp_apply, RingHom.comp_apply, coneRank_logConeMap_C]
      have h1 : (Φ : MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE) →+* Dd.polyRing)
          (MvPolynomial.C (Ideal.Quotient.mk _ d)) = MvPolynomial.C (Ideal.Quotient.mk Dd.P d) := by
        rw [RingEquiv.coe_toRingHom, hΦ, MvPolynomial.rename_C, MvPolynomial.map_C]
        rfl
      rw [h1, coneRankData_grMap_C]
      rw [Ideal.Quotient.mk_algebraMap]
      show Ideal.Quotient.mk _ (φ (algebraMap D _ d)) = _
      rw [AlgEquiv.commutes]
    · intro v
      rcases v with j | k
      · rw [RingHom.comp_apply, RingHom.comp_apply, coneRank_logConeMap_X]
        have h1 : (Φ : MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE) →+* Dd.polyRing)
            (MvPolynomial.X (Sum.inl j)) = (MvPolynomial.X (show Fin Dd.e from j) : Dd.polyRing) := by
          rw [RingEquiv.coe_toRingHom, hΦ, MvPolynomial.rename_X, MvPolynomial.map_X]
          rfl
        rw [h1, coneRankData_grMap_X]
        show Ideal.Quotient.mk _ (φ (logVertexY x Y e N nY nE j)) = _
        rw [hφY]
      · exact Fin.elim0 k.1
  let _ := (logConeMap x Y e N nY nE).toModule
  let _ : Module Dd.polyRing Dd.gr := Dd.grAlgebra.toModule
  refine (logBasicMu_genericRank_congr (Φ : _ →+* Dd.polyRing) Φ.bijective ψ.toAddEquiv ?_).trans
    rfl
  intro p z
  change ψ (logConeMap x Y e N nY nE p * z) = Dd.grMap (Φ p) * ψ z
  rw [map_mul, hcomp p]

end ConeRankS0

end LargeCharacteristic.Mixed

end
