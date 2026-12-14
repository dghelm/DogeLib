import KnownAnswers.Proposals.AuxPowCoinbaseBranchBound
import KnownAnswers.Proposals.AuxPowCoinbaseBranchBoundFixtures
import KnownAnswers.Proposals.AuxPowCoinbaseBranchBoundMined
import KnownAnswers.Proposals.ExampleFaultyLocktime
import KnownAnswers.Proposals.ExampleVersionVerify
import KnownAnswers.Proposals.No64ByteTransactions
import KnownAnswers.Proposals.RelativeLockTime
import KnownAnswers.Proposals.RelativeLockTimeOpcode
import KnownAnswers.Proposals.RelativeLockTimeSequence

/-! Known answers of the proposed-revisions library, one module for each example and for each proposed revision. -/

/-- Named checks for the known answers of the proposed-revisions library, in alphabetical order. -/
def KnownAnswers.Proposals.checks : List (String × IO Nat) := [
  ("auxPowCoinbaseBranchBound", KnownAnswers.Proposals.AuxPowCoinbaseBranchBound.check),
  ("auxPowCoinbaseBranchBoundFixtures", KnownAnswers.Proposals.AuxPowCoinbaseBranchBoundFixtures.check),
  ("auxPowCoinbaseBranchBoundMined", KnownAnswers.Proposals.AuxPowCoinbaseBranchBoundMined.check),
  ("exampleFaultyLocktime", KnownAnswers.Proposals.ExampleFaultyLocktime.check),
  ("exampleVersionVerify", KnownAnswers.Proposals.ExampleVersionVerify.check),
  ("no64ByteTransactions", KnownAnswers.Proposals.No64ByteTransactions.check),
  ("relativeLockTime", KnownAnswers.Proposals.RelativeLockTime.check),
  ("relativeLockTimeOpcode", KnownAnswers.Proposals.RelativeLockTimeOpcode.check),
  ("relativeLockTimeSequence", KnownAnswers.Proposals.RelativeLockTimeSequence.check)
]
