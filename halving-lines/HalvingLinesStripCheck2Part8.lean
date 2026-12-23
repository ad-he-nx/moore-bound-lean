module

public import HalvingLinesStripData2

@[expose] public section


namespace HalvingLines
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem stripCertificate2_chunk64 : stripCertificateChunkCheck30 2 stripCertificate2 16384 = true := by
  decide +kernel

theorem stripCertificate2_chunk65 : stripCertificateChunkCheck30 2 stripCertificate2 16640 = true := by
  decide +kernel

theorem stripCertificate2_chunk66 : stripCertificateChunkCheck30 2 stripCertificate2 16896 = true := by
  decide +kernel

theorem stripCertificate2_chunk67 : stripCertificateChunkCheck30 2 stripCertificate2 17152 = true := by
  decide +kernel

theorem stripCertificate2_chunk68 : stripCertificateChunkCheck30 2 stripCertificate2 17408 = true := by
  decide +kernel

theorem stripCertificate2_chunk69 : stripCertificateChunkCheck30 2 stripCertificate2 17664 = true := by
  decide +kernel

theorem stripCertificate2_chunk70 : stripCertificateChunkCheck30 2 stripCertificate2 17920 = true := by
  decide +kernel

theorem stripCertificate2_chunk71 : stripCertificateChunkCheck30 2 stripCertificate2 18176 = true := by
  decide +kernel

end HalvingLines
