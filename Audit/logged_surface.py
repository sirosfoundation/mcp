# Registration names from the corresponding CR10 audit.
ROOT = 'CredProofs.Paper.Generic.LoggedRecovery'
MODELS = ('CredProofs.Model.Logged', 'CredProofs.Model.LoggedExample')
SURFACE = {*MODELS, ROOT}
PREFIX = 'CredProofs.LogReview.'
NAMES = ('Example.separation', 'logged_bounds', 'unique_of_full_coverage',
         'loggedViaUniqueVector')
ORIGINAL = ('CR10LogCheck', 'CR10AttributionTransfer')
PORT = tuple('CredProofs.Theory.Attribution.' + x for x in ORIGINAL)
